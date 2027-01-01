# One-command Lake verification of upward2Spectral1894

> In this repository the Lake project is in `lean/`, so a path written `src/…` below is `lean/src/…`, and "the repository root" of the tested build is `lean/`.

**PASS.** One invocation in a fresh, private Git clone finished with exit status **0**. The build ran for **11:08:14.450000** (40094.45 seconds). It started at 2026-12-31T13:50:28-08:00 and ended at 2027-01-01T00:58:43-08:00. The two propositions remain explicit assumptions.

## Command

From the repository root, with the pinned Lean distribution on PATH, the complete build command was

```sh
lake build
```

The command had no target argument and no preliminary Lake update, cache retrieval or build. Timing includes Lake’s dependency resolution and excludes the local snapshot creation, clone, version query and post-build checks. The compiler was Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, on arm64 macOS. The Lake version was `5.0.0-src+5045d00`.

| Measured item | Result |
|---|---:|
| External Lean modules including 4,138 Mathlib files | 4,398 |
| Bundled OAI Lean modules | 809 |
| Other project root modules | 3,670 |
| Project skel modules | 3,186 |
| Import closure including SK1894End | 12,063 |
| Independent Check1894 | 1 |
| **Total distinct Lean modules** | **12,064** |
| Project modules including the check with warnings as errors | 7,666 |

The Lake summary reads **Build completed successfully (12080 jobs).**. A Lake job can be a build task other than a Lean module. I counted the actual module files and matched every expected name to an object and a nonsynthetic Lake trace. There were no extra Lean modules. The project invocations recorded `-DwarningAsError=true -j1`. Dependency options came from their pinned packages.

## Axiom printout from Check1894

```text
'Erdos366.Skeleton.Neutral.upward2Spectral1894' depends on axioms: [propext, Classical.choice, Quot.sound]
'independentCheck1894' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These lines agree with [the earlier source rebuild](rebuild-report.md). The statement checked was `Spectral96 → Erdos366Paper.HypothesisB → Erdos366Paper.NoSolution`. A standard axiom list verifies the logical dependency of the implication. It does not prove either premise.

## What was built

The test began with no `.lake` directory and no Lean objects in a local Git clone of snapshot `790510149ea68c9323a538e6c193dfca2312bca3`. The build used an isolated home and temporary directory, no incoming LEAN_PATH, and Git’s file transport only. The URLs in the manifest were resolved using process-local Git insteadOf mappings to existing local repositories. No remote transfer was tested. External source revisions and all input hashes were checked after compilation. The repeated local Git checkouts were independent of all compiled objects from the direct rebuild.

For this test `LAKE_NO_CACHE=1`, `LAKE_ARTIFACT_CACHE=0`, `MATHLIB_NO_CACHE_ON_UPDATE=1`, `LEAN_NUM_THREADS=4`, `LEAN_IMPORT_WORKERS=1`, `GIT_ALLOW_PROTOCOL=file` and offline npm settings were used. These describe the environment. The package does not embed the Mac’s Git redirects. A separate machine needs access to the pinned repositories through its own Git configuration. Only the compiler distribution and its system libraries were used precompiled.

**All 809 OAI files are included under `src/OAI/`.** The tested build compiled those files locally. It never fetched openai/math. Their bytes match commit `d8a83e95f2784780115951f4e26343f0de305676` at `lean/OAI/`, as detailed in the [file table](oai-file-audit.csv). The eight package revisions in the original dependencies table match the Lake configuration and the checked-out commits. The manifest also pins Cli, needed by importGraph during resolution. No Cli Lean module is imported.

The repository ZIP has the complete Lake input tree at the archive root. It contains the three configuration files and all 7,666 Lean files, including `src/Check1894.lean`. The six extra files in the local Git snapshot are inspection or serial-replay aids, unused by Lake and omitted as requested — `SHA256SUMS`, `assets.tsv`, `build-order.py`, `build-order.txt`, `dependencies.tsv`, `order.tsv`. No compiled output, Git data or package checkout is included. The build ran on the original clone, and I compared every archived input to it byte for byte. This was one build, without a second invocation on the repacked ZIP.

Lake log · Timing and exit record · Repository checksum. The SHA-256 of the raw Lake log is `7f501acb8aec002e2ae4447f5a93675aed853b926be79e8a71000e93d00d8ef4`. The local logs are separate from the repository archive.
