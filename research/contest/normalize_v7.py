"""Prepare a local copy of the user's V7 for a like-for-like Windows test.

No network and no compiler invocation. Input is either the .cpp text or the
JSON response saved from https://v3.api.judge.yosupo.jp/submissions/427343 .
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json


def prepare(path):
    source=path.read_text(encoding="utf-8-sig")
    if path.suffix.lower()==".json":
        doc=json.loads(source)
        info=doc["overview"]
        if info["id"]!=427343 or info["user_name"]!="xiaowang5242":
            raise ValueError("expected submission 427343")
        source=doc["source"]
    source=source.replace("\r","").rstrip()+"\n"
    if sha256(source.encode()).hexdigest()!="fe9bac240da7299a827e2581e6037d804f22be4c7a95c48d80226c26a5c8cbf3":
        raise ValueError("the normalized V7 source digest differs")
    source=source.replace("alignas(2097152)","alignas(4096)")
    source=source.replace("#include <bits/stdc++.h>","""#include <bits/stdc++.h>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#endif""")
    source=source.replace("int main() {","""int main() {
#ifdef _WIN32
    if(_setmode(_fileno(stdin),_O_BINARY)<0 || _setmode(_fileno(stdout),_O_BINARY)<0) return 1;
#endif""")
    if sha256(source.encode()).hexdigest()!="d7232d09adc1ecb87df566ae9e5874f92d539fbdcafdcc2c9fc6aaa4183e010a":
        raise ValueError("unexpected comparison source")
    return source


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("source",type=Path)
    p.add_argument("destination",type=Path)
    a=p.parse_args()
    if a.source.resolve()==a.destination.resolve():
        raise ValueError("use a separate output path")
    a.destination.write_text(prepare(a.source),encoding="utf-8",newline="\n")
