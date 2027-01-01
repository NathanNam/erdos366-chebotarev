# erdos366-chebotarev

Lean 4 sources, search code and documentation for

> N. D. H. Nam and B. Y. Nam, *Erdős Problem 366: a formal reduction to the
> Chebotarev density theorem and a finite computation* (version 2 of Hexagon 2612.09075).

**Status of this file: draft prepared for a private repository. Nothing here has been published.**

## What is proved

[Erdős Problem 366](https://www.erdosproblems.com/366) asks whether a powerful
integer `n` can have a cube-full successor `n+1`. The main theorem is

```lean
theorem Erdos366.Skeleton.Neutral.upward2Spectral1894 :
    Spectral96 → Erdos366Paper.HypothesisB → Erdos366Paper.NoSolution
```

where

- `Erdos366Paper.NoSolution` is `¬∃ n : ℕ, 0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)`;
- `Spectral96` (`Erdos366.Skeleton.Prime.Spectral96`) is an estimate for the
  distribution of primes in a fixed totally imaginary Galois number field, with
  the classical error term `x·exp(-c·√log x)`;
- `Erdos366Paper.HypothesisB` (`Weighted93.Predecessors200`) is a finite
  statement about 21,526,908,667 triples.

Lean reports that the theorem depends on no axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

## What is not proved in Lean

This is a reduction, and the two premises are **assumptions** of the formal theorem.

1. **`Spectral96` is not formalized.** It follows from the effective Chebotarev
   density theorem (Lagarias–Odlyzko 1977, Theorem 9.2; Das–Kadiri–Ng,
   arXiv:2508.09480, Corollary 1.4) by a written argument:
   [`docs/chebotarev-derivation.md`](docs/chebotarev-derivation.md). That
   argument was produced and checked by AI systems. No person has verified it.
2. **`HypothesisB` rests on computations outside Lean.** Four programs examined
   the same domain and found no exception: see [`search/`](search) and
   [`docs/search-note.md`](docs/search-note.md). All four were written within
   this project.
3. **Lean checks proofs, not meanings.** That the Lean statements say what the
   paper says depends on a short list of definitions, reproduced with commentary
   in [`docs/statement-audit.md`](docs/statement-audit.md).

The method is that of the OpenAI preprint *Absolute spectral height inequalities
on the projective line* (December 14, 2026). This repository formalizes the part
of that argument needed for Problem 366, for the objects of this application
only. It is not a formalization of the general theorems of that preprint.

## Layout

| Path | Contents |
|---|---|
| `lean/` | The import closure of the main theorem: `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and `src/` with 6,856 project modules, the 809 OpenAI library files (`src/OAI`, unchanged) and the check file `Check1894.lean`. Mathlib and the other public libraries are fetched at pinned revisions. |
| `search/` | The four search programs, their logs and checksums. `search/fourth/` is the program written separately from the statement of the hypothesis. |
| `docs/` | Statement audit, Chebotarev derivation, search note, the two build records, and the third-party inventory (`third-party.md`, `oai-file-audit.csv`). |
| `paper/` | The short paper and the long companion (LaTeX and PDF). |

## Building the Lean proof

Requirements: [elan](https://github.com/leanprover/elan), Git, about 25 GB of
free disk space, and many hours. The toolchain is `leanprover/lean4:v4.34.1`.

```sh
cd lean
lake build
```

This is the command that was tested. In a fresh clone with no compiled files and
with all caches disabled, it finished with exit status 0 after 11 h 8 min on an
Apple silicon Mac and built 12,064 modules: 4,398 from Mathlib and the other
public libraries, the 809 OpenAI library files under `lean/src/OAI`, 6,856
project modules, and `Check1894`. See
[`docs/lake-build-report.md`](docs/lake-build-report.md).

Two things were **not** tested and are worth knowing:

- In the test the pinned dependencies were resolved from local Git mirrors. A
  build that fetches them from GitHub should behave the same, but has not been run.
- The test built Mathlib from source. Using the Mathlib cache
  (`lake exe cache get`) would save about two hours; it has not been tried with
  this configuration.

The last module built is `Check1894`, which restates the theorem and prints its
axioms. The expected output is

```
'Erdos366.Skeleton.Neutral.upward2Spectral1894' depends on axioms: [propext, Classical.choice, Quot.sound]
'independentCheck1894' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An earlier module-by-module rebuild is recorded in
[`docs/rebuild-report.md`](docs/rebuild-report.md) and
[`docs/rebuild-passes.tsv`](docs/rebuild-passes.tsv).

## Rerunning the search

[`search/README.md`](search/README.md) gives the exact commands, the compiler
versions and the expected output for the first three programs, and
[`docs/search-note.md`](docs/search-note.md) explains what each one checks.
The quickest check recounts the domain only:

```sh
cd search
shasum -a 256 -c SHA256SUMS
python3 -B recount.py
```

The fourth program, written separately from the statement of the hypothesis, is
in [`search/fourth/`](search/fourth/README.md). Its checksum file also lists
`jobs.txt`, which is not stored here; `make_jobs.py` regenerates it.

## Provenance

The Lean development and three of the search programs were written by GPT-6.3
Astra (OpenAI, through Codex). Claude Fable 5.2 (Anthropic) reviewed statements,
carried out an independent build, wrote the fourth search program and drafted
the papers. Nathan Dae Hyun Nam chose the problem, directed the work and takes
responsibility for it. Most Lean proofs have been read only by the program that
wrote them; their correctness rests on the Lean kernel. Human review is limited
to two definitional checks described in the paper.

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

## Earlier version

The first version, which assumed the inequality of the OpenAI preprint, is at
<https://hexagonmath.org/2612.09075v1>, with sources at
<https://github.com/NathanNam/erdos366-conditional>.
