/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.MainTheorem11
public import EllipticSchanuel.PoleFreeQuasiperiod
public import EllipticSchanuel.SemiEllipticSchanuel
public import EllipticSchanuel.LogsAndZeta

/-!
# Integrated Main Theorems (`C10`–`C14`)

Connects Track A (`thm_1_1_elliptico_toric`, `C08`) with Track B (`C09`–`C14`) to expose
all remaining public theorem declarations matching `Challenge.lean` verbatim.
-/

@[expose] public section

namespace EllipticSchanuel

/-- **C10 (Theorem 1.2 — Split Semi-Elliptic Schanuel Conjecture, BW Conj. 2.1):** -/
theorem thm_1_2_split_semi_elliptic_schanuel (E : OrientedLattice)
    (H : Theorem11Premises E) (Q : QuasiperiodBridge E)
    {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (hp : ∀ i, p i ∉ E.lattice)
    (ht_ind : LinearIndependent ℚ t)
    (hp_ind : LinearIndependent E.endField p) :
    ((theta ∈ Submodule.span ℚ (Set.range t) ∧
        (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
      ((s + 2 * n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p)) ∧
    (¬ (theta ∈ Submodule.span ℚ (Set.range t) ∧
        (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
      ((s + 2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p)) :=
  thm_1_2_split_semi_elliptic_schanuel_of_thm11 E H.classicalWeierstrass Q t p hp ht_ind hp_ind
    ((thm_1_1_elliptico_toric E H).1 t p hp).2

/-- **C11 (Corollary 1.3 — Elliptic Schanuel Conjecture, BW Conj. 2.2):** -/
theorem cor_1_3_elliptic_schanuel (E : OrientedLattice)
    (H : Theorem11Premises E) (Q : QuasiperiodBridge E)
    {n : ℕ} (p : Fin n → ℂ)
    (hp : ∀ i, p i ∉ E.lattice)
    (hp_ind : LinearIndependent E.endField p) :
    ((2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK Fin.elim0 p) :=
  cor_1_3_elliptic_schanuel_of_thm11 E H.classicalWeierstrass Q p hp hp_ind
    ((thm_1_1_elliptico_toric E H).1 Fin.elim0 p hp).2

/-- **C12 (Theorem 1.4(1) Conditional Deduction — Split Semi-Elliptic Logarithms, BW Conj. 2.4):** -/
theorem thm_1_4_part1_semi_elliptic_logs (E : OrientedLattice)
    (hg2 : E.g₂ ∈ Qbar) (hg3 : E.g₃ ∈ Qbar)
    (H : Theorem11Premises E) (Q : QuasiperiodBridge E)
    (EA : EllipticAlgebraBridge E hg2 hg3)
    {s n m : ℕ} (hm : m ≤ n) (t : Fin s → ℂ) (p : Fin n → ℂ)
    (ht_ind : LinearIndependent ℚ t)
    (ht_exp : ∀ l, Complex.exp (t l) ∈ Qbar)
    (hp : ∀ i, p i ∉ E.lattice)
    (hp_ind : LinearIndependent E.endField p)
    (hp_wp : ∀ i : Fin n, i.val < m → E.wp (p i) ∈ Qbar)
    (hp_zeta : ∀ j : Fin n, m ≤ j.val → E.zeta (p j) ∈ Qbar) :
    AlgebraicIndependent Qbar (Sum.elim t p) :=
  thm_1_4_part1_semi_elliptic_logs_of_thm11 E hg2 hg3 H.classicalWeierstrass Q EA hm t p
    ht_ind ht_exp hp hp_ind hp_wp hp_zeta
    ((thm_1_1_elliptico_toric E H).1 t p hp).2

/-- **C13 (Theorem 1.4(2) Conditional Deduction — Weierstrass `ζ`-Conjecture, BW Conj. 2.8):** -/
theorem thm_1_4_part2_zeta_conjecture (E : OrientedLattice)
    (hg2 : E.g₂ ∈ Qbar) (hg3 : E.g₃ ∈ Qbar)
    (H : Theorem11Premises E) (Q : QuasiperiodBridge E)
    (EA : EllipticAlgebraBridge E hg2 hg3)
    (p α : ℂ) (hp : p ∉ E.lattice) (hzeta : E.zeta p ∈ Qbar)
    (hα_alg : α ∈ Qbar) (hα_ne : α ≠ 0) (hα_aut : α ∉ E.autGroup) :
    α * p ∉ E.lattice ∧ E.zeta (α * p) ∉ Qbar :=
  thm_1_4_part2_zeta_conjecture_of_thm11 E hg2 hg3 H.classicalWeierstrass Q EA p α
    hp hzeta hα_alg hα_ne hα_aut
    (fun q hq => ((thm_1_1_elliptico_toric E H).1 Fin.elim0 q hq).2)

/-- **C14 (Corollary 1.5 Conditional Packaging — All Seven `[BW25]` Statements under `FullSevenPremises`):** -/
theorem cor_1_5_all_seven_bw_conjectures (E : OrientedLattice) (P : FullSevenPremises E) :
    -- Conjectures 4.1 & 4.3
    (∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ), (∀ i, p i ∉ E.lattice) →
      ((sPrime t + 4 / E.kDeg + 2 * E.nPrime p : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer t p)) ∧
    -- Conjecture 2.1
    (∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ), (∀ i, p i ∉ E.lattice) →
      LinearIndependent ℚ t → LinearIndependent E.endField p →
      ((theta ∈ Submodule.span ℚ (Set.range t) ∧
          (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
        ((s + 2 * n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p)) ∧
      (¬ (theta ∈ Submodule.span ℚ (Set.range t) ∧
          (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
        ((s + 2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p))) ∧
    -- Conjecture 2.2
    (∀ {n : ℕ} (p : Fin n → ℂ), (∀ i, p i ∉ E.lattice) → LinearIndependent E.endField p →
      ((2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK Fin.elim0 p)) ∧
    -- Conjecture 2.3 (Split Semi-Elliptic LW, with pole avoidance)
    SplitSemiEllipticLW E ∧
    -- Conjecture 2.4
    (∀ (_ : E.g₂ ∈ Qbar) (_ : E.g₃ ∈ Qbar) {s n m : ℕ}, m ≤ n →
      ∀ (t : Fin s → ℂ) (p : Fin n → ℂ),
        LinearIndependent ℚ t → (∀ l, Complex.exp (t l) ∈ Qbar) →
        (∀ i, p i ∉ E.lattice) → LinearIndependent E.endField p →
        (∀ i : Fin n, i.val < m → E.wp (p i) ∈ Qbar) →
        (∀ j : Fin n, m ≤ j.val → E.zeta (p j) ∈ Qbar) →
        AlgebraicIndependent Qbar (Sum.elim t p)) ∧
    -- Conjecture 2.8
    (∀ (_ : E.g₂ ∈ Qbar) (_ : E.g₃ ∈ Qbar) (p α : ℂ),
      p ∉ E.lattice → E.zeta p ∈ Qbar → α ∈ Qbar → α ≠ 0 → α ∉ E.autGroup →
      α * p ∉ E.lattice ∧ E.zeta (α * p) ∉ Qbar) :=
  cor_1_5_all_seven_bw_conjectures_of_thm11 E P
    (fun t p hp => (thm_1_1_elliptico_toric E P.toTheorem11Premises).1 t p hp)

end EllipticSchanuel
