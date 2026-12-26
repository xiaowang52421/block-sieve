"""Fetch the two external dependencies for compare_wiki.cpp, then verify hashes."""
import hashlib
import html
import io
import re
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

WIKI = "https://oi-wiki.org/math/number-theory/hyperbola/"
ACL = "https://codeload.github.com/atcoder/ac-library/zip/refs/tags/v1.6"
REFERENCE_SHA = "311a1c429b863ef774a71d45f2f5bbbb0b98a046cb78cb911d22422e778f7f1b"
ACL_SHA = "bd6972dc842fd8ecc7c8ffac1d3fb5ee951a3c86e01955ecf8387c8df01101a5"

def get(local, url):
    if Path(local).is_file():
        return Path(local).read_bytes()
    with urlopen(url, timeout=45) as r:
        return r.read()

def verify(blob, sha):
    if hashlib.sha256(blob).hexdigest() != sha:
        raise SystemExit("Source has changed. Check the reference before benchmarking.")

def save(path, data):
    file = Path(path)
    if file.exists() and file.read_bytes() != data:
        raise SystemExit("Refusing to overwrite a different file: " + path)
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_bytes(data)

page = get("hyperbola.html", WIKI).decode("utf-8").replace("\r\n", "\n")
code = next(b for b in re.findall(r"<pre[^>]*>(.*?)</pre>", page, re.S)
            if "block_sieve_convolute" in b)
data = (html.unescape(re.sub(r"<[^>]*>", "", code)).strip()+"\n").encode()
verify(data, REFERENCE_SHA)
archive = get("acl.zip", ACL)
verify(archive, ACL_SHA)
save("reference.inc", data)
with ZipFile(io.BytesIO(archive)) as z:
    for entry in z.namelist():
        if re.fullmatch(r"ac-library-1\.6/atcoder/[a-z0-9_.]+", entry):
            save("deps/"+entry.split("/", 1)[1], z.read(entry))
print("OI Wiki code and ACL v1.6 verified.")
