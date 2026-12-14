//! Minimal MCP server over stdio. Untrusted driver code: every request is
//! answered by elaborating to a core package and replaying it in the kernel.

use std::io::{self, BufRead};
use std::process::ExitCode;

use hyperion_kernel::{Failure, Kind, Limits, Snapshot, replay};

use crate::json::{self, Json};

pub fn serve() -> ExitCode {
    let stdin = io::stdin();
    let mut line = String::new();
    loop {
        line.clear();
        match stdin.lock().read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {}
            Err(error) => {
                eprintln!("mcp: cannot read stdin: {error}");
                return ExitCode::from(2);
            }
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let request = match json::parse(trimmed) {
            Ok(request) => request,
            Err(message) => {
                println!("{}", error(&Json::Null, -32700, &message).to_text());
                continue;
            }
        };
        if let Some(response) = handle(&request) {
            println!("{}", response.to_text());
        }
    }
    ExitCode::SUCCESS
}

fn handle(request: &Json) -> Option<Json> {
    let id = request.get("id").cloned().unwrap_or(Json::Null);
    let method = request.get("method").and_then(Json::as_str).unwrap_or("");
    if method.is_empty() {
        return Some(error(&id, -32600, "missing method"));
    }
    if matches!(id, Json::Null) && method.starts_with("notifications/") {
        return None;
    }
    let result = match method {
        "initialize" => Ok(Json::Obj(vec![
            (
                "protocolVersion".to_owned(),
                Json::Str("2024-11-05".to_owned()),
            ),
            (
                "capabilities".to_owned(),
                Json::Obj(vec![("tools".to_owned(), Json::Obj(Vec::new()))]),
            ),
            (
                "serverInfo".to_owned(),
                Json::Obj(vec![
                    ("name".to_owned(), Json::Str("hyperion-tt".to_owned())),
                    ("version".to_owned(), Json::Str("1.0.0".to_owned())),
                ]),
            ),
        ])),
        "ping" => Ok(Json::Obj(Vec::new())),
        "tools/list" => Ok(Json::Obj(vec![("tools".to_owned(), tools())])),
        "tools/call" => call_tool(request.get("params")),
        other => Err((-32601, format!("unknown method {other}"))),
    };
    Some(match result {
        Ok(result) => response(&id, result),
        Err((code, message)) => error(&id, code, &message),
    })
}

fn response(id: &Json, result: Json) -> Json {
    Json::Obj(vec![
        ("jsonrpc".to_owned(), Json::Str("2.0".to_owned())),
        ("id".to_owned(), id.clone()),
        ("result".to_owned(), result),
    ])
}

fn error(id: &Json, code: i64, message: &str) -> Json {
    Json::Obj(vec![
        ("jsonrpc".to_owned(), Json::Str("2.0".to_owned())),
        ("id".to_owned(), id.clone()),
        (
            "error".to_owned(),
            Json::Obj(vec![
                ("code".to_owned(), Json::Num(code)),
                ("message".to_owned(), Json::Str(message.to_owned())),
            ]),
        ),
    ])
}

fn tools() -> Json {
    let tool = |name: &str, description: &str, property: &str| {
        Json::Obj(vec![
            ("name".to_owned(), Json::Str(name.to_owned())),
            ("description".to_owned(), Json::Str(description.to_owned())),
            (
                "inputSchema".to_owned(),
                Json::Obj(vec![
                    ("type".to_owned(), Json::Str("object".to_owned())),
                    (
                        "properties".to_owned(),
                        Json::Obj(vec![(
                            property.to_owned(),
                            Json::Obj(vec![("type".to_owned(), Json::Str("string".to_owned()))]),
                        )]),
                    ),
                    (
                        "required".to_owned(),
                        Json::Arr(vec![Json::Str(property.to_owned())]),
                    ),
                ]),
            ),
        ])
    };
    Json::Arr(vec![
        tool(
            "check",
            "Elaborate and check a Hyperion-TT source",
            "source",
        ),
        tool(
            "explain",
            "Check a source and explain the first failure",
            "source",
        ),
        tool("replay", "Replay a HYTT package from a file path", "path"),
        tool(
            "normalize",
            "Print a declaration normal form from a package path",
            "path",
        ),
    ])
}

fn call_tool(params: Option<&Json>) -> Result<Json, (i64, String)> {
    let params = params.ok_or((-32602, "missing params".to_owned()))?;
    let name = params
        .get("name")
        .and_then(Json::as_str)
        .ok_or((-32602, "missing tool name".to_owned()))?;
    let arguments = params.get("arguments");
    match name {
        "check" => {
            let source = string_arg(arguments, "source")?;
            let (text, is_error) = check_source(&source);
            Ok(tool_result(text, is_error))
        }
        "explain" => {
            let source = string_arg(arguments, "source")?;
            let (text, is_error) = explain_source(&source);
            Ok(tool_result(text, is_error))
        }
        "replay" => {
            let path = string_arg(arguments, "path")?;
            let (text, is_error) = replay_path(&path);
            Ok(tool_result(text, is_error))
        }
        "normalize" => {
            let path = string_arg(arguments, "path")?;
            let index = arguments
                .and_then(|arguments| arguments.get("index"))
                .and_then(Json::as_i64);
            let (text, is_error) = normalize_path(&path, index);
            Ok(tool_result(text, is_error))
        }
        other => Err((-32602, format!("unknown tool {other}"))),
    }
}

fn string_arg(arguments: Option<&Json>, key: &str) -> Result<String, (i64, String)> {
    arguments
        .and_then(|arguments| arguments.get(key))
        .and_then(Json::as_str)
        .map(str::to_owned)
        .ok_or((-32602, format!("missing string argument {key}")))
}

fn tool_result(text: String, is_error: bool) -> Json {
    Json::Obj(vec![
        (
            "content".to_owned(),
            Json::Arr(vec![Json::Obj(vec![
                ("type".to_owned(), Json::Str("text".to_owned())),
                ("text".to_owned(), Json::Str(text)),
            ])]),
        ),
        ("isError".to_owned(), Json::Bool(is_error)),
    ])
}

fn check_source(source: &str) -> (String, bool) {
    match hyperion_front::compile(source) {
        Ok(bytes) => match replay(&bytes, &Limits::default()) {
            Ok(snapshot) => (summarize(&snapshot).to_text(), false),
            Err(failure) => (failure_json(&failure).to_text(), true),
        },
        Err(message) => (elaboration_json(&message).to_text(), true),
    }
}

fn explain_source(source: &str) -> (String, bool) {
    match hyperion_front::compile(source) {
        Ok(bytes) => match replay(&bytes, &Limits::default()) {
            Ok(snapshot) => (summarize(&snapshot).to_text(), false),
            Err(failure) => (failure_json(&failure).to_text(), true),
        },
        Err(message) => (elaboration_json(&message).to_text(), true),
    }
}

fn replay_path(path: &str) -> (String, bool) {
    match std::fs::read(path) {
        Ok(bytes) => match replay(&bytes, &Limits::default()) {
            Ok(snapshot) => (summarize(&snapshot).to_text(), false),
            Err(failure) => (failure_json(&failure).to_text(), true),
        },
        Err(error) => (
            Json::Obj(vec![("io".to_owned(), Json::Str(error.to_string()))]).to_text(),
            true,
        ),
    }
}

fn normalize_path(path: &str, only: Option<i64>) -> (String, bool) {
    match std::fs::read(path) {
        Ok(bytes) => match replay(&bytes, &Limits::default()) {
            Ok(snapshot) => {
                let mut declarations = Vec::new();
                for index in 0..snapshot.len() {
                    if only.is_some_and(|only| only != index as i64) {
                        continue;
                    }
                    declarations.push(Json::Obj(vec![
                        ("index".to_owned(), Json::Num(index as i64)),
                        (
                            "name".to_owned(),
                            Json::Str(snapshot.name(index).unwrap_or("").to_owned()),
                        ),
                        (
                            "normal".to_owned(),
                            Json::Str(snapshot.normal(index).unwrap_or_default()),
                        ),
                    ]));
                }
                (
                    Json::Obj(vec![
                        ("accepted".to_owned(), Json::Bool(true)),
                        ("declarations".to_owned(), Json::Arr(declarations)),
                    ])
                    .to_text(),
                    false,
                )
            }
            Err(failure) => (failure_json(&failure).to_text(), true),
        },
        Err(error) => (
            Json::Obj(vec![("io".to_owned(), Json::Str(error.to_string()))]).to_text(),
            true,
        ),
    }
}

fn summarize(snapshot: &Snapshot) -> Json {
    let mut declarations = Vec::new();
    for index in 0..snapshot.len() {
        declarations.push(Json::Obj(vec![
            ("index".to_owned(), Json::Num(index as i64)),
            (
                "name".to_owned(),
                Json::Str(snapshot.name(index).unwrap_or("").to_owned()),
            ),
            (
                "type".to_owned(),
                Json::Str(snapshot.ty(index).unwrap_or_default()),
            ),
            (
                "normal".to_owned(),
                Json::Str(snapshot.normal(index).unwrap_or_default()),
            ),
        ]));
    }
    Json::Obj(vec![
        ("accepted".to_owned(), Json::Bool(true)),
        ("count".to_owned(), Json::Num(snapshot.len() as i64)),
        ("nodes".to_owned(), Json::Num(snapshot.nodes() as i64)),
        ("declarations".to_owned(), Json::Arr(declarations)),
    ])
}

fn failure_json(failure: &Failure) -> Json {
    Json::Obj(vec![
        ("accepted".to_owned(), Json::Bool(false)),
        (
            "kind".to_owned(),
            Json::Str(kind_name(failure.kind()).to_owned()),
        ),
        ("rule".to_owned(), Json::Str(failure.rule().to_owned())),
        (
            "message".to_owned(),
            Json::Str(failure.message().to_owned()),
        ),
    ])
}

fn elaboration_json(message: &str) -> Json {
    Json::Obj(vec![
        ("accepted".to_owned(), Json::Bool(false)),
        ("kind".to_owned(), Json::Str("elaboration".to_owned())),
        ("message".to_owned(), Json::Str(message.to_owned())),
    ])
}

fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::InvalidEncoding => "invalid_encoding",
        Kind::IllScoped => "ill_scoped",
        Kind::IllTyped => "ill_typed",
        Kind::Inconclusive => "inconclusive",
        Kind::ResourceLimit => "resource_limit",
        Kind::InternalFault => "internal_fault",
    }
}
