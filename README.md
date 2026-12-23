# The Elliptic Schanuel Conjecture Holds, Completing All Seven Bertolin-Waldschmidt Conjectures

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/VKSUT.KCKUI  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25559969  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25150874  
**Hexagon:** https://hexagonmath.org/2612.01656  
**Companion series:** Paper 4 of 4 (capstone) on semi-abelian, semi-elliptic, and modular Schanuel theory.  

## Abstract

We prove the Split Semi-Elliptic and Elliptic Schanuel Conjectures for every complex lattice Omega in C, with no algebraicity restriction on g_2, g_3 or j(Omega), building on our companion papers (which handle fixed algebraic curves and Conjecture 2.3 via uniform subgroup transfer) and the December 2026 period-monodromy, Mumford–Tate, and exponential Schanuel preprints of OpenAI. For transcendental j(Omega) and points independent modulo periods, torsion, and 2 pi i Q, we transfer the varying Legendre parameter onto a smooth open of the subgroup graph closure, prove via Lang–Néron finite generation and 2-adic Kummer divisibility that elliptic-translation geometric monodromy is Zariski dense in SL_2 semidirect (Q^2)^m, separate elliptic translations from correlated toric monodromy via [p, p] = p and [l, l] = p + 0, and project onto exponential differential independence for exact rank 4 + 2m + r (Conjectures 4.1 and 4.3). A pole-free period-intersection count then deduces Conjectures 2.1, 2.2, 2.4, and 2.8, completing all seven split semi-elliptic conjectures of Bertolin and Waldschmidt (2025).

## Files

- `paper/elliptic_schanuel_bertolin_waldschmidt_v3.pdf` — Focused manuscript PDF (`v3`).
- `paper/elliptic_schanuel_bertolin_waldschmidt_v3.tex` — Standalone public LaTeX source (`v3`).
- `lean/` — Lean 4 formalization companion (pinned at tag [`v2.01`](https://github.com/david44hello/paper_elliptic-schanuel-conjecture-bertolin-waldschmidt/tree/v2.01/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_elliptic-schanuel-conjecture-bertolin-waldschmidt/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). 0 of 1 checked statements are proved unconditionally, and 1 (the pure-Mathlib algebraic core of Section 3: the mod-4 congruence, minus-identity exclusion, polynomial vanishing on 2*nu*Z for nu > 0, unipotent generation, and Lie-algebra span of Lemma 3.1, the Schur annihilator for proper invariant rational subspaces, rational 1-cocycle splitting with integral clearing, and the 2^n-divisibility torsion criterion for finitely generated abelian groups of Lemma 3.3, and the perfect-derived bracket separation and full differential-rank identity of Section 3.3) is proved from trace-zero and surjective elliptic-projection hypotheses for the bracket-separation clause and kernel containment and projected rank 1 + r for the differential-rank clause, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1, 1.2, and 1.4, Corollaries 1.3 and 1.5, Lemma 3.2, Lemma 4.1, and the geometric and analytic realization of Lemmas 3.1 and 3.3 and Section 3.3 are not formalized as stated.

## Companion Papers

- Paper 1: *Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with pi* — [Hexagon 2612.01582](https://hexagonmath.org/2612.01582) | [Zenodo DOI 10.5281/zenodo.25142725](https://doi.org/10.5281/zenodo.25142725) | [GitHub](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel)
- Paper 2: *Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves* — [Hexagon 2612.01622](https://hexagonmath.org/2612.01622) | [Zenodo DOI 10.5281/zenodo.25147188](https://doi.org/10.5281/zenodo.25147188) | [GitHub](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic)
- Paper 3: *Abelian Lindemann–Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True* — [Hexagon 2612.01642](https://hexagonmath.org/2612.01642) | [Zenodo DOI 10.5281/zenodo.25149898](https://doi.org/10.5281/zenodo.25149898) | [GitHub](https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel)

## Rights

Manuscript and LaTeX source: Copyright © Dave Goel 2026–now. All rights reserved. Lean 4 formalization (`lean/` at tag `v2.01`): Apache License 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:40:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
