#!/usr/bin/env python3
"""Verify exact public payload and create a deterministic scientific archive."""
from hashlib import sha256
from pathlib import Path
from io import BytesIO
import gzip
import tarfile

root = Path(__file__).resolve().parents[1]
manifest = root / "SHA256SUMS"
members = {}
for line in manifest.read_text().splitlines():
    digest, name = line.split("  ", 1)
    rel = Path(name)
    assert not rel.is_absolute() and ".." not in rel.parts and name not in members
    item = root / rel
    assert item.is_file() and not item.is_symlink()
    data = item.read_bytes()
    assert sha256(data).hexdigest() == digest, name
    members[name] = data
members["SHA256SUMS"] = manifest.read_bytes()
buffer = BytesIO()
with gzip.GzipFile(fileobj=buffer, filename="", mode="wb", mtime=0, compresslevel=9) as gz:
    with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as arc:
        for name in sorted(members):
            item = tarfile.TarInfo("warehouse-order-targets/" + name)
            item.mode = 0o644
            item.mtime = 1798243200
            item.size = len(members[name])
            arc.addfile(item, BytesIO(members[name]))
out = root / ".work/warehouse-order-targets.tar.gz"
out.parent.mkdir(exist_ok=True)
out.write_bytes(buffer.getvalue())
with tarfile.open(out) as arc:
    assert len(arc.getmembers()) == len(members)
    for member in arc.getmembers():
        assert member.isfile()
        name = member.name.removeprefix("warehouse-order-targets/")
        assert arc.extractfile(member).read() == members[name]
print(f"{sha256(out.read_bytes()).hexdigest()}  {out.name}")
