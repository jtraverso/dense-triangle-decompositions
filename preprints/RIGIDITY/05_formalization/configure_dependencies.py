"""Point the audited Lake project at locally built dependency libraries."""
import json
import sys
from pathlib import Path


directory = Path(__file__).resolve().parent
receipt = json.loads((directory / "evidence/source-receipt.json").read_text(encoding="utf-8"))
roles = receipt["dependency_artifact_roots"]
artifacts = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
if set(artifacts) != set(roles):
    raise SystemExit("The dependency names must match dependency_artifact_roots in the source receipt.")
roots = {name: Path(value).resolve(strict=True) for name, value in artifacts.items()}
for module, location in receipt["direct_external_imports"].items():
    if not (roots[location["root"]] / location["file"]).is_file():
        raise SystemExit(f"Missing artifact for {module} in {location['root']}.")
for index, role in enumerate(roles):
    name = f"paperCDependency{index}"
    package = directory / "lean/dependencies" / name
    package.mkdir(parents=True, exist_ok=True)
    (package / "lakefile.toml").write_text(f'name = "{name}"\nleanLibDir = {json.dumps(roots[role].as_posix(), ensure_ascii=False)}\n',
                                         encoding="utf-8")
    manifest = {"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": name}
    (package / "lake-manifest.json").write_text(json.dumps(manifest) + "\n", encoding="utf-8")
print(f"Configured {len(roles)} local dependency libraries.")
