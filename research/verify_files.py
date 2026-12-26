"""Check the content and file names in an extracted release."""
from pathlib import Path
from hashlib import sha256


def verify(root):
    target = root / "SHA256SUMS.txt"
    lines = target.read_text(encoding="utf-8").splitlines()
    checked = set()
    for line in lines:
        digest, name = line.split("  ", 1)
        path = (root / name).resolve(strict=True)
        if not path.is_relative_to(root) or not path.is_file():
            raise ValueError(name)
        if path in checked or sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Duplicate entry or invalid digest for {name}")
        checked.add(path)
    actual = {p.resolve() for p in root.rglob("*") if p.is_file() and p != target}
    if checked != actual:
        raise ValueError(f"Unlisted or missing files: {checked ^ actual}")
    print(f"Verified {len(checked)} files.")


if __name__ == "__main__":
    verify(Path(__file__).resolve().parent)

