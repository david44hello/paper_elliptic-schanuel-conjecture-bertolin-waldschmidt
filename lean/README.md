# Pure Legendre monodromy, SL₂(ℚ) Schur-cocycle splitting, and perfect-derived separation

The [single compared theorem](RegistryChallenge.lean) proves the mod-4/mod-2 congruence and `-I₂` exclusion on `Subgroup.closure {u₀, u₁}` in `SL₂(ℤ)`, polynomial vanishing on `{2 ν k : k ∈ ℤ}`, unipotent generation of `SL₂(ℂ)`, the `E, F, [E, F]` span of `sl₂(ℂ)`, the `SL₂(ℚ)` integral Schur annihilator, `H¹(SL₂(ℚ), ℚ²) = 0` with cleared rational cocycle identity `a w + N • c(a) = w`, that divisibility by every `2^n` in a finitely generated abelian group implies torsion, the span-of-brackets separation `[l, l] = p ⊕ 0` in `gl₂(ℂ) × (ℂ²)ᵐ × ℂʳ`, and exact full differential rank `4 + 2m + r`, formalizing the pure algebraic core of [Section 3 (lines 449–459, 510–524, 533–537, 543, and 553–555)](https://doi.org/10.5281/zenodo.25150874) (also posted on [Hexagon](https://hexagonmath.org/2612.01656)).

The [proof](RegistrySolution.lean) imports only Mathlib, and both statement and proof use zero custom definitions, zero custom interface structures, and zero custom axioms. The [guide](WHAT_TO_READ.md) explains the group-theoretic, representation-theoretic, Lie-algebraic, and abelian-group arguments and lists the [16 separate supporting declarations](CLAIM_MAP.tsv) in `EllipticSchanuel` (7 unconditional declarations and 9 conditional formal reductions on explicit external interfaces). The comparison excludes index-2 membership in `Γ(2)`, geometric monodromy pullback and Zariski-closure passage, analytic graph closure `R°` and Maurer–Cartan ODE transport (Lemma 3.2), geometric cocycle identification, Lang–Néron finite generation and Riemann existence `2^n`-division lifting, exponential differential independence (line 551), Lemma 4.1, and Theorems 1.1, 1.2, 1.4 and Corollaries 1.3 and 1.5 (all seven Bertolin–Waldschmidt conjectures).

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 17 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
