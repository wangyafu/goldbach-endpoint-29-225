#!/usr/bin/env python3
"""Prepare pinned upstream dependencies for building and auditing GoldbachB1.

This script performs no modification to any upstream Lean source file:
1. Downloads the pinned `goldbach-frontier` revision into `.upstream/frontier`.
2. Checks out the pinned Mathlib and Lake dependencies from `lake-manifest.json`
   into `.lake/packages` so `b1/` shares the root checkout.
3. Materializes and SHA-256-verifies the 481 `release-lib` Lean source files from
   `leanprover-community/riemann-hypothesis` per `MANIFEST.sha256`.
4. Copies `scripts/lakefile-b1-overlay.toml` (which adds the existing `VendorBridge`
   roots to `globs`) and writes a local, gitignored `b1/lake-manifest.json`.
5. Optionally fetches the public Mathlib `.olean` cache (`--fetch-mathlib-cache`)
   and/or verifies and unpacks the prebuilt Linux archives (`--unpack-linux-caches`).
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import shutil
import subprocess
import tarfile
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
DEFAULT_UPSTREAM_DIR = REPO_ROOT / ".upstream"

FRONTIER_REPO = "2batsloverandomartifactromps-dotcom/goldbach-frontier"
FRONTIER_SHA = "4824ce79dba1e714a50467412abaca049ce4b352"
RELEASE_REPO = "leanprover-community/riemann-hypothesis"
RELEASE_SHA = "40e56bab026552e089d7afcfeff08d2defb9c005"

LINUX_CACHE_ARCHIVES = {
    "B1-and-T12-Linux.tar.gz": (
        59152414,
        "9ea89d587ad95c1d8714fa362dc9d2874bc23cf01b0254ec4e7af954fbe8560d",
    ),
    "B1-compact-GRH-Linux.tar.gz": (
        1199270208,
        "436dc23427a9d2c015b961308bf866eb647321426e9831c7798f2c98ddf7fe26",
    ),
    "B1-Goldbach-and-support-Linux.tar.gz": (
        1276936608,
        "e7103870d2c95879fa0e8cc967414f33f82cf4fc8b2f67dd1fc9d91940b60bd2",
    ),
}


def run(*args: str, cwd: Path | None = None) -> None:
    subprocess.run(list(args), cwd=cwd, check=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def fetch_github_tarball(repo: str, revision: str, destination: Path, cache_dir: Path) -> None:
    marker = destination / ".source-commit"
    if marker.is_file():
        actual = marker.read_text(encoding="utf-8").strip()
        if actual != revision:
            raise RuntimeError(
                f"{destination} has revision {actual}, expected {revision}"
            )
        return

    cache_dir.mkdir(parents=True, exist_ok=True)
    tarball = cache_dir / f"{destination.name}-{revision[:8]}.tar.gz"
    if not tarball.is_file():
        partial = tarball.with_suffix(".part")
        url = f"https://codeload.github.com/{repo}/tar.gz/{revision}"
        print(f"Fetching pinned source {repo}@{revision[:10]} ...", flush=True)
        run("curl", "-fSL", "--retry", "4", "-o", str(partial), url)
        partial.replace(tarball)

    destination.mkdir(parents=True, exist_ok=True)
    run("tar", "-xzf", str(tarball), "--strip-components=1", "-C", str(destination))
    marker.write_text(revision + "\n", encoding="utf-8")


def checkout_lake_package(package: dict) -> None:
    path = REPO_ROOT / ".lake" / "packages" / package["name"]
    path.mkdir(parents=True, exist_ok=True)
    rev = package["rev"]
    if not (path / ".git").is_dir():
        run("git", "init", "-q", str(path))
    remotes = subprocess.check_output(["git", "remote"], cwd=path, text=True).split()
    if "origin" not in remotes:
        run("git", "remote", "add", "origin", package["url"], cwd=path)
    current = subprocess.run(
        ["git", "rev-parse", "--verify", "HEAD"],
        cwd=path,
        text=True,
        capture_output=True,
    )
    if current.stdout.strip() != rev:
        print(f"Fetching pinned Lake dependency {package['name']}@{rev[:10]} ...", flush=True)
        run("git", "-c", "http.version=HTTP/1.1", "fetch", "--depth=1", "origin", rev, cwd=path)
        run("git", "checkout", "-q", "--detach", rev, cwd=path)
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if actual != rev:
        raise RuntimeError(f"Package {package['name']} checked out at {actual}, expected {rev}")


def ensure_release_lib(frontier_dir: Path, cache_dir: Path) -> None:
    dest = frontier_dir / "lean" / "vendor" / "release-lib"
    manifest_file = dest / "MANIFEST.sha256"
    lines = [line for line in manifest_file.read_text(encoding="utf-8").splitlines() if line.strip()]
    with tempfile.TemporaryDirectory(prefix="release-source-", dir=cache_dir) as tmp:
        original = Path(tmp) / "release"
        for line in lines:
            digest, name = line.split(maxsplit=1)
            rel = PurePosixPath(name.removeprefix("*"))
            if rel.is_absolute() or ".." in rel.parts:
                raise ValueError(f"Unsafe path in MANIFEST.sha256: {name}")
            target = dest / rel
            if not target.exists():
                fetch_github_tarball(RELEASE_REPO, RELEASE_SHA, original, cache_dir)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original / "src" / rel, target)
            if sha256_file(target) != digest:
                raise RuntimeError(f"SHA-256 mismatch for release-lib file: {target}")
    print(f"Verified pinned release-lib source files: {len(lines)}", flush=True)


def write_b1_manifest(manifest: dict, frontier_dir: Path) -> None:
    overlay_src = SCRIPTS_DIR / "lakefile-b1-overlay.toml"
    overlay_dst = frontier_dir / "lakefile-b1-overlay.toml"
    shutil.copyfile(overlay_src, overlay_dst)

    packages = []
    for pkg in manifest["packages"]:
        entry = {
            "name": pkg["name"],
            "scope": pkg["scope"],
            "configFile": pkg["configFile"],
            "manifestFile": pkg["manifestFile"],
            "type": "path",
            "inherited": True,
            "dir": str((REPO_ROOT / ".lake" / "packages" / pkg["name"]).resolve()),
        }
        packages.append(entry)

    packages.extend(
        [
            {
                "name": "goldbach_t12",
                "type": "path",
                "dir": str(REPO_ROOT.resolve()),
                "inherited": False,
                "configFile": "lakefile.toml",
                "manifestFile": "lake-manifest.json",
            },
            {
                "name": "goldbach_frontier",
                "type": "path",
                "dir": str(frontier_dir.resolve()),
                "inherited": False,
                "configFile": "lakefile-b1-overlay.toml",
                "manifestFile": "lake-manifest.json",
            },
        ]
    )

    out_path = REPO_ROOT / "b1" / "lake-manifest.json"
    out_path.write_text(
        json.dumps(
            {
                "version": "1.2.0",
                "packagesDir": ".lake/packages",
                "packages": packages,
                "name": "goldbach_b1",
                "lakeDir": ".lake",
                "fixedToolchain": False,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    print(f"Wrote local manifest: {out_path}", flush=True)


def unpack_linux_caches(cache_dir: Path, frontier_dir: Path, skip_sha256: bool) -> None:
    found = [name for name in LINUX_CACHE_ARCHIVES if (cache_dir / name).is_file()]
    if not found:
        raise SystemExit(
            f"No expected Linux cache archives found in {cache_dir}. Expected any of: "
            + ", ".join(LINUX_CACHE_ARCHIVES)
        )

    for name in found:
        archive_path = cache_dir / name
        expected_bytes, expected_sha = LINUX_CACHE_ARCHIVES[name]
        actual_bytes = archive_path.stat().st_size
        if actual_bytes != expected_bytes:
            raise RuntimeError(
                f"Size mismatch for {name}: got {actual_bytes}, expected {expected_bytes}"
            )
        if not skip_sha256:
            print(f"Verifying SHA-256 of {name} ...", flush=True)
            actual_sha = sha256_file(archive_path)
            if actual_sha != expected_sha:
                raise RuntimeError(
                    f"SHA-256 mismatch for {name}: got {actual_sha}, expected {expected_sha}"
                )

        print(f"Unpacking {name} ...", flush=True)
        extracted = 0
        with tarfile.open(archive_path, "r:gz") as tf:
            for member in tf.getmembers():
                if not member.isfile():
                    continue
                rel = PurePosixPath(member.name)
                if rel.is_absolute() or ".." in rel.parts:
                    raise RuntimeError(f"Unsafe tar member path: {member.name}")
                if rel.parts[:1] == ("project",):
                    sub = PurePosixPath(*rel.parts[1:])
                    if sub.parts[:2] not in {(".lake", "build"), ("b1", ".lake")}:
                        continue
                    dest = REPO_ROOT / sub
                elif rel.parts[:2] == ("upstream", "frontier"):
                    sub = PurePosixPath(*rel.parts[2:])
                    if sub.parts[:2] != (".lake", "build"):
                        continue
                    dest = frontier_dir / sub
                else:
                    continue
                dest.parent.mkdir(parents=True, exist_ok=True)
                src_stream = tf.extractfile(member)
                if src_stream is None:
                    continue
                with src_stream, dest.open("wb") as out_stream:
                    shutil.copyfileobj(src_stream, out_stream, 1024 * 1024)
                extracted += 1
        print(f"Extracted {extracted} artifact files from {name}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--upstream-dir",
        type=Path,
        default=DEFAULT_UPSTREAM_DIR,
        help="Directory to store pinned upstream checkouts (default: ./.upstream)",
    )
    parser.add_argument(
        "--fetch-mathlib-cache",
        action="store_true",
        help="Run `lake exe cache get` in the repo root after checking out dependencies.",
    )
    parser.add_argument(
        "--unpack-linux-caches",
        type=Path,
        default=None,
        help="Directory containing downloaded Linux .tar.gz build caches to verify and unpack.",
    )
    parser.add_argument(
        "--skip-cache-sha256",
        action="store_true",
        help="Skip SHA-256 check when unpacking Linux cache tarballs (not recommended).",
    )
    args = parser.parse_args()

    upstream_dir = args.upstream_dir.resolve()
    frontier_dir = upstream_dir / "frontier"
    tarball_cache = upstream_dir / "tarballs"
    upstream_dir.mkdir(parents=True, exist_ok=True)
    tarball_cache.mkdir(parents=True, exist_ok=True)

    manifest = json.loads((REPO_ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    with ThreadPoolExecutor(max_workers=6) as pool:
        frontier_job = pool.submit(
            fetch_github_tarball, FRONTIER_REPO, FRONTIER_SHA, frontier_dir, tarball_cache
        )
        pkg_jobs = [pool.submit(checkout_lake_package, pkg) for pkg in manifest["packages"]]
        frontier_job.result()
        release_job = pool.submit(ensure_release_lib, frontier_dir, tarball_cache)
        for job in pkg_jobs:
            job.result()
        release_job.result()

    write_b1_manifest(manifest, frontier_dir)

    if args.fetch_mathlib_cache:
        print("Downloading public Mathlib cache ...", flush=True)
        run("lake", "--no-ansi", "exe", "cache", "get", cwd=REPO_ROOT)

    if args.unpack_linux_caches is not None:
        unpack_linux_caches(args.unpack_linux_caches.resolve(), frontier_dir, args.skip_cache_sha256)

    print("Upstream setup complete.", flush=True)


if __name__ == "__main__":
    main()
