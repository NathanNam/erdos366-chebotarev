# Clean rebuild of upward2Spectral1894

**Lean aborted on OrthoShape at 10:20:10 PST after 6,285 recorded passes. The same file passed on retry.** The empty compiler log and the macOS diagnostic report identify a SIGABRT during module import, in the region reader's cleanup following a memory allocator error. They give no proof-level diagnostic or established root cause. The isolated retry kept the same source, compiler, options and fresh import tree. It took 9.555 seconds and printed only standard axioms. The other three in-flight outputs had no recorded exit status. I set them aside and recompiled OrthoLabels, BG79Finish and BE78Select before using them. There were 0 additional automatically retried aborts. All modules have passing records and no source changes were made.

## Crash and recovery

The controller and macOS recorded the following details. The stack excerpt omits unrelated machine data.

```text
FAIL 5832 OrthoShape 2026-12-31T10:20:10-08:00 8214.401 (5832, 'OrthoShape', -6, '2026-12-31T10:20:10-08:00', '')
lean-2026-12-31-102013.ips   SHA-256 20b713f33e04108a9754b40cf1f2864f858d7358564038dff6ca11e5e2ecbaec
2026-12-31 10:20:10.4359 -0800  lean  EXC_CRASH / SIGABRT
__pthread_kill
pthread_kill
abort
malloc_vreport
malloc_report
___BUG_IN_CLIENT_OF_LIBMALLOC_POINTER_BEING_FREED_WAS_NOT_ALLOCATED
lean::region_reader::~region_reader()
lean_compacted_region_read
l___private_Lean_Environment_0__Lean_readModuleDataPartsOfMod
```

| Job | Module | Earlier record | Verified run | Exit status | Seconds |
|---:|---|---|---|---:|---:|
| 5,832 | OrthoShape | SIGABRT, no object | PASS in isolation | 0 | 9.555 |
| 5,840 | OrthoLabels | Unconfirmed | PASS on recheck | 0 | 8.111 |
| 6,144 | BG79Finish | Unconfirmed | PASS on recheck | 0 | 7.692 |
| 6,219 | BE78Select | Unconfirmed | PASS on recheck | 0 | 7.325 |

The last two modules emitted no diagnostic text. Their exit checks and output files are recorded in the combined log.

## Complete pass audit

**Every one of the 12,064 modules has a recorded PASS with Lean exit status 0.** The [pass table](rebuild-passes.tsv) lists one verified success per module, with no missing, duplicate or extra entries relative to the order. The zero column is decoded from the controllers' PASS condition. The raw PASS lines do not contain a separate numeric exit field. In the serial, parallel and resumed controllers a nonzero Lean return code prevented that line from being recorded. The isolated run likewise checked return code zero, an object on disk and the absence of sorryAx before writing its PASS record. The crash remains visible and is excluded from the passing count.

I switched schedulers after module 3,537. Reserving module 3,538’s empty job log caused the serial Python controller to exit with `FileExistsError` before it launched that compiler. The parallel controller compiled that module successfully, once. The recorded handoff preserved the full serial prefix.

The full non-toolchain import closure of `SK1894End` compiled from source, followed by the independent theorem. The wall time for the whole build and final check was **5:46:45** (about 20,805 seconds). This includes the handoff and excludes staging, archiving and post-build verification. The first start time was recorded to the second, so overall timing is approximate to one second.

| Scope | Modules | Sum of compiler process times, seconds |
|---|---:|---:|
| Mathlib and seven other external packages | 4,398 | 8177.956 |
| OAI source modules in the project | 809 | 2568.328 |
| Remaining root project modules | 3,670 | 22904.500 |
| skel modules, including SK1894End | 3,186 | 29745.838 |
| **Import closure including target** | **12,063** | **63396.622** |
| Additional Check1894 | 1 | 7.962 |

There were **12,064** distinct successful module checks in **12,068** Lean compilation attempts, counting the aborts and three unrecorded workers. Modules 1–3,537 ran serially. The remaining 8,527 used up to four concurrent processes, each with one Lean thread, in the same clean build tree. The table sums only the timed passing jobs. These overlap and exclude driver overhead and discarded attempts. I checked that every direct dependency passed before the dependent job started. Start 2026-12-31T08:03:16-08:00. Finish 2026-12-31T13:50:01-08:00.

## Exact check

```lean
import SK1894End

open Erdos366.Skeleton.Prime

theorem independentCheck1894 :
    Spectral96 → Erdos366Paper.HypothesisB → Erdos366Paper.NoSolution :=
  Erdos366.Skeleton.Neutral.upward2Spectral1894

#print Erdos366.Skeleton.Neutral.upward2Spectral1894
#print axioms Erdos366.Skeleton.Neutral.upward2Spectral1894
#print axioms independentCheck1894
```

The fresh compiler returned

```text
theorem Erdos366.Skeleton.Neutral.upward2Spectral1894 : Spectral96 →
  Erdos366Paper.HypothesisB → Erdos366Paper.NoSolution :=
fun hd scan =>
  Erdos366.Skeleton.Neutral.upward3Frame1492 (Erdos366.Skeleton.Neutral.remainingSpectral1894 hd)
    (Erdos366.Skeleton.Neutral.oldStages_of_density hd) scan
'Erdos366.Skeleton.Neutral.upward2Spectral1894' depends on axioms: [propext, Classical.choice, Quot.sound]
'independentCheck1894' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard Lean axioms. The conditional theorem still requires both named inputs. This audit supplies neither as a Lean proof.

## Isolation and scope

- Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
- The build started with an empty object directory. Only the specified Lean distribution and its system libraries (Init, Lean, Std and Lake) were used precompiled. Every other reachable Lean file, including Mathlib and OAI, was copied as source, hashed and compiled in dependency order. The five ProofWidgets JavaScript files are text inputs for `include_str`. No JavaScript ran.
- Each fresh process used `-j1 -DwarningAsError=true` with only the new output tree on `LEAN_PATH`. Mathlib also used the options printed in the packaged driver, including its own weak unreachable-tactic linter setting. No project definitions were edited. Source-local options remain as written.
- The closure is transitive reachability by Lean import headers, including public and meta imports. It includes whole imported modules, not just the declarations that happen to occur in a proof term. The check file is the only added Lean module.
- The combined log records ordinal, module name, seconds for that module, total elapsed seconds and source SHA-256 on each PASS line. Ordinals refer to order.tsv even when jobs finish out of order. BEGAN gives the corresponding parallel job’s start time in elapsed seconds. For offline inspection the per-module outputs are in trial/logs and retrylogs. The source and object trees belong solely to this replay. A separate audit matched every PASS against the build order and source hashes and checked the objects, diagnostic logs and both axiom lists.

## Independent replay

Trimmed source ZIP · SHA-256. I independently re-parsed the staged Lean headers. The ZIP has 7,665 project Lean modules, the check file, build metadata and manifest. No external library modules or compiled objects are in it. The eight external source revisions are in `dependencies.tsv`. Their reachable files are hashed in `order.tsv`. `assets.tsv` pins the five ProofWidgets text inputs. The outer digest covers `SHA256SUMS` itself. The archive was unpacked separately and the manifest and closure checked there.

On the original Mac, run from the project’s outputs directory. Use another fresh directory name if the example destination exists. On another machine substitute the corresponding package and compiler paths. The ZIP’s offline driver requires Python 3.9 or newer and runs in strict serial order. It uses the same sources, compiler options and isolation as the recorded run. The scheduling change only affects concurrency.

```sh
shasum -a 256 -c Erdos366-two-premise-closure.zip.sha256
mkdir independent1894
unzip -q Erdos366-two-premise-closure.zip -d independent1894
cd independent1894
shasum -a 256 -c SHA256SUMS
packages="../../work/overlap366/adapter/.lake/packages"
compiler="../../work/overlap366/leanhome/toolchains/leanprover--lean4---v4.34.1/bin/lean"
python3 -B build-order.py --packages "$packages" --verify
python3 -B build-order.py --packages "$packages" --lean "$compiler" --out ../independent1894-build > ../independent1894.log 2>&1
```

[Statement audit](statement-audit.md) · Spectral96 citation audit · [Hypothesis B computation](search-note.md).
