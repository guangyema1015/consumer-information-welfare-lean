# Consumer Information and Welfare under Algorithmic Pricing
[![Verify Lean proofs](https://github.com/guangyema1015/consumer-information-welfare-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/guangyema1015/consumer-information-welfare-lean/actions/workflows/verify.yml)

This repository contains Lean 4 proofs for the theoretical results in the
17 December 2026 draft of *Consumer Information and Welfare under Algorithmic Pricing*.
The [paper-to-proof map](THEOREM_MAP.md) lists the assumptions, the corresponding
Lean statements, and the scope of each result.

| Result | What the proof establishes | Main Lean file |
| --- | --- | --- |
| Proposition 1 | Existence and uniqueness of the symmetric one-shot equilibrium, including the boundary cases | [Laws.lean](Laws.lean) |
| Proposition 2(i) | Greater dispersion weakly reduces the mass of shoppers won by a fixed price cut | [Pressure.lean](Pressure.lean) |
| Proposition 2(ii) | Greater dispersion strictly reduces the marginal current-profit gain from cutting prices when shoppers are present | [Consequences.lean](Consequences.lean) |
| Corollary 1 | At a fixed mean below the monopoly price and fixed shape, a higher shopper share requires a larger scale to restore stationarity, if possible | [Consequences.lean](Consequences.lean) |
| Proposition 3 | With independent draws from a common symmetric law, the direct marginal welfare value of information increases with dispersion | [Consequences.lean](Consequences.lean) |

The proof of Proposition 2(ii) compares two dispersion levels directly, rather
than following every step of Appendix B.2. This is a theory supplement only.
It does not verify the simulations, numerical maximisers or empirical estimates.
No manuscript, price histories or training software are included.

## Reproduce the check

Download the [source ZIP](https://github.com/guangyema1015/consumer-information-welfare-lean/archive/refs/heads/main.zip) or clone the repository. Install Git, the Lean
toolchain manager [elan](https://github.com/leanprover/elan) and Python 3.9+
(standard library only). Run from the directory containing this README.
Internet access is needed the first time for the toolchain, pinned dependencies
and Mathlib's compiled cache. The files in this archive are source files,
not precompiled proofs.

```sh
lean --version
lake exe cache get
lake env python3 verify.py
```

If your Python executable is `python`, substitute that for `python3`.
On Windows with the Python launcher, `lake env py -3 verify.py` is another option.
The first command should report **Lean 4.28.0-rc1**. Do not run `lake update`:
the archive includes the exact dependency manifest. If downloading a cache is
not possible, a local build of the locked dependencies is needed instead.

**Expected final line:** `PASS: 68 named theorems and lemmas; no warnings, proof placeholders or nonstandard axiom dependencies.`

For a fresh transcript, append `--log my-check.txt` to the audit command.
The [reference log](verification.txt) records the local check. The Python runner checks all nine dependency revisions, compiles all six
local modules in a new temporary directory in dependency order, and inspects
Lean's transitive axiom reports. It does not rely on previous local build outputs.
It rejects warnings, missing audit targets, prohibited proof shortcuts and any
dependency beyond `propext`, `Classical.choice`, and `Quot.sound`.
The Lean kernel checks the proofs; Python just orchestrates and checks the report.

For an ordinary Lake build without the additional Python checks:

```sh
lake build
lake env lean PriceTheory.lean
```

The last command prints one axiom report per result. A successful build does
not by itself certify that a mathematical statement captures the intended
economics. Inspect [the map](THEOREM_MAP.md) and the indicated definitions.

## Files

| File | Contents |
| --- | --- |
| [Equilibrium.lean](Equilibrium.lean) | Stage payoffs, support, best replies and a rank-based equilibrium argument |
| [Laws.lean](Laws.lean) | Probability-measure existence and uniqueness, ties, boundaries, expected payoff |
| [Pressure.lean](Pressure.lean) | Switching mass, integral differentiation, comparative statics and stationarity |
| [Welfare.lean](Welfare.lean) | Direct value, reflection, strictness, welfare and variance accounting |
| [Consequences.lean](Consequences.lean) | Bounded-density bridge, boundary laws, order, uniform width, marginal welfare |
| [PriceTheory.lean](PriceTheory.lean) | Imports the development and prints all axiom dependencies |
| [verify.py](verify.py) | Clean-source audit; uses the Lean executable from the pinned toolchain |
| [verification.txt](verification.txt) | Local reference run, including source hashes and axiom dependencies |
| [lake-manifest.json](lake-manifest.json), [lakefile.toml](lakefile.toml), [lean-toolchain](lean-toolchain) | Locked dependencies and build configuration |

Mathlib revision: `5352afccd6866369be9de43f5b7ec47203555f44`.
The reference audit used a local cache of the pinned Git checkouts. Package paths
and operating-system version strings may differ. Source hashes refer to the
exact file bytes in the ZIP; changing line endings may change a hash without
changing a theorem. `SHA256SUMS` lists the files in this release.

## Scope and provenance

This version covers the formal statements described in the
[paper-to-proof map](THEOREM_MAP.md). For a reproducible reference, cite the
specific Git commit or tagged release rather than the moving main branch.
OpenAI Codex assisted in drafting the Lean sources, verification script and
documentation. No AI output is treated as a proof by the checker.
