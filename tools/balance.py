"""Report the bracket balance of each top-level form in a source file."""
import sys

def main(path: str) -> int:
    text = open(path, encoding="utf-8").read()
    depth = 0
    start = 0
    line = 1
    bad = 0
    for index, character in enumerate(text):
        if character == "\n":
            line += 1
        elif character == ";" and depth == 0:
            pass
        elif character == "(":
            if depth == 0:
                start = line
            depth += 1
        elif character == ")":
            depth -= 1
            if depth < 0:
                print(f"{path}:{line}: unexpected ')'")
                return 1
    if depth != 0:
        print(f"{path}: unclosed, depth {depth} (last form opened at line {start})")
        bad = 1
    return bad

if __name__ == "__main__":
    sys.exit(max(main(p) for p in sys.argv[1:]))
