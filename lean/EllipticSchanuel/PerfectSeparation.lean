/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.AmbientGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Perfect-Derived Separation and Exact Full Differential Rank (§3.3)

Proves over `ℂ` (`char ≠ 2`):
1. `p ⊕ 0 = perfectIdeal ℂ m r = (sl₂(ℂ) ⋉ (ℂ²)ᵐ) ⊕ 0` is perfect (`[p, p] = p`), and for
   any Lie subalgebra `l ≤ monodromyAmbient ℂ m r = p ⊕ ℂʳ` projecting surjectively onto
   `p ⊕ 0`, its derived subalgebra `[l, l]` equals `p ⊕ 0` (killing all correlated toric
   translations identically).
2. `ker(dπ_tor) = p ⊕ 0` has `ℂ`-dimension `3 + 2m`, and any `ℂ`-subspace `Ax ≤ Lie(M_amb, ℂ)`
   containing `p ⊕ 0` with `finrank ℂ (dπ_tor(Ax)) = 1 + r` has `finrank ℂ Ax = 4 + 2m + r`.
-/

@[expose] public section

namespace EllipticSchanuel

namespace PerfectSeparation

private def matH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def matE : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def matF : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private def lieH (m r : ℕ) : AmbientLie ℂ m r := ⟨matH, 0, 0⟩
private def lieE (m r : ℕ) : AmbientLie ℂ m r := ⟨matE, 0, 0⟩
private def lieF (m r : ℕ) : AmbientLie ℂ m r := ⟨matF, 0, 0⟩

private lemma lieH_mem (m r : ℕ) : lieH m r ∈ perfectIdeal ℂ m r := by
  refine ⟨?_, rfl⟩
  simp [lieH, matH, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma lieE_mem (m r : ℕ) : lieE m r ∈ perfectIdeal ℂ m r := by
  refine ⟨?_, rfl⟩
  simp [lieE, matE, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma lieF_mem (m r : ℕ) : lieF m r ∈ perfectIdeal ℂ m r := by
  refine ⟨?_, rfl⟩
  simp [lieF, matF, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma bracket_prAb_eq {m r : ℕ} {x y : AmbientLie ℂ m r}
    (hx : x ∈ monodromyAmbient ℂ m r) (hy : y ∈ monodromyAmbient ℂ m r) :
    ⁅x, y⁆ = ⁅prAb m r x, prAb m r y⁆ := by
  have hx0 : x.X.trace = 0 := hx
  have hy0 : y.X.trace = 0 := hy
  ext : 1
  · rfl
  · funext i; rfl
  · funext j
    show x.X.trace * y.v j - y.X.trace * x.v j = x.X.trace * 0 - y.X.trace * 0
    simp [hx0, hy0]

private lemma bracket_H_E (m r : ℕ) : ⁅lieH m r, lieE m r⁆ = (2 : ℂ) • lieE m r := by
  ext : 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lieH, lieE, matH, matE]
    norm_num
  · funext i j; simp [lieH, lieE]
  · funext j; simp [lieH, lieE]

private lemma bracket_H_F (m r : ℕ) : ⁅lieH m r, lieF m r⁆ = (-2 : ℂ) • lieF m r := by
  ext : 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lieH, lieF, matH, matF]
    norm_num
  · funext i j; simp [lieH, lieF]
  · funext j; simp [lieH, lieF]

private lemma bracket_E_F (m r : ℕ) : ⁅lieE m r, lieF m r⁆ = lieH m r := by
  ext : 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lieH, lieE, lieF, matH, matE, matF]
  · funext i j; simp [lieH, lieE, lieF]
  · funext j; simp [lieH, lieE, lieF]

private def vecPlus {m r : ℕ} (u : Fin m → Fin 2 → ℂ) : AmbientLie ℂ m r :=
  ⟨0, fun i => ![u i 0, 0], 0⟩

private def vecMinus {m r : ℕ} (u : Fin m → Fin 2 → ℂ) : AmbientLie ℂ m r :=
  ⟨0, fun i => ![0, u i 1], 0⟩

private lemma vecPlus_mem {m r : ℕ} (u : Fin m → Fin 2 → ℂ) :
    vecPlus (r := r) u ∈ perfectIdeal ℂ m r := ⟨by simp [vecPlus], rfl⟩

private lemma vecMinus_mem {m r : ℕ} (u : Fin m → Fin 2 → ℂ) :
    vecMinus (r := r) u ∈ perfectIdeal ℂ m r := ⟨by simp [vecMinus], rfl⟩

private lemma bracket_H_vecPlus {m r : ℕ} (u : Fin m → Fin 2 → ℂ) :
    ⁅lieH m r, vecPlus (r := r) u⁆ = vecPlus (r := r) u := by
  ext : 1
  · simp [lieH, vecPlus]
  · funext i k
    fin_cases k <;> simp [lieH, matH, vecPlus]
  · funext j; simp [lieH, vecPlus]

private lemma bracket_H_vecMinus {m r : ℕ} (u : Fin m → Fin 2 → ℂ) :
    ⁅lieH m r, vecMinus (r := r) u⁆ = -vecMinus (r := r) u := by
  ext : 1
  · simp [lieH, vecMinus]
  · funext i k
    fin_cases k <;> simp [lieH, matH, vecMinus]
  · funext j; simp [lieH, vecMinus]

/-- Explicit linear equivalence `perfectIdeal ℂ m r ≃ₗ[ℂ] (Fin 3 → ℂ) × (Fin m → Fin 2 → ℂ)`. -/
private def perfectIdealEquiv (m r : ℕ) :
    (perfectIdeal ℂ m r : Submodule ℂ (AmbientLie ℂ m r)) ≃ₗ[ℂ]
      (Fin 3 → ℂ) × (Fin m → Fin 2 → ℂ) where
  toFun ξ := (![ξ.1.X 0 0, ξ.1.X 0 1, ξ.1.X 1 0], ξ.1.u)
  invFun p :=
    ⟨⟨!![p.1 0, p.1 1; p.1 2, -p.1 0], p.2, 0⟩,
     ⟨by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two], rfl⟩⟩
  left_inv := by
    rintro ⟨⟨X, u, v⟩, htr, hv⟩
    ext : 1
    ext : 1
    · ext i j
      have htr' : X 0 0 + X 1 1 = 0 := by
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
      fin_cases i <;> fin_cases j <;> simp
      linear_combination -htr'
    · rfl
    · simpa using hv.symm
  right_inv := by
    rintro ⟨a, u⟩
    ext i
    · fin_cases i <;> simp
    · rfl
  map_add' x y := by
    ext : 1
    · ext i; fin_cases i <;> rfl
    · rfl
  map_smul' c x := by
    ext : 1
    · ext i; fin_cases i <;> rfl
    · rfl

end PerfectSeparation

/-- **C06 (§3.3 Perfect-Derived Separation):** -/
theorem perfect_derived_separation {m r : ℕ}
    (lAlg : LieSubalgebra ℂ (AmbientLie ℂ m r))
    (hl : lAlg ≤ monodromyAmbient ℂ m r)
    (hsurj : ∀ ξ ∈ perfectIdeal ℂ m r, ∃ η ∈ lAlg, prAb m r η = ξ) :
    (∀ x ∈ lAlg, ∀ y ∈ lAlg, ⁅x, y⁆ ∈ perfectIdeal ℂ m r) ∧
    (∀ ξ ∈ perfectIdeal ℂ m r,
      ξ ∈ Submodule.span ℂ {z | ∃ x ∈ lAlg, ∃ y ∈ lAlg, z = ⁅x, y⁆}) := by
  constructor
  · intro x hx y hy
    have hx0 : x.X.trace = 0 := hl hx
    have hy0 : y.X.trace = 0 := hl hy
    refine ⟨?_, ?_⟩
    · show (x.X * y.X - y.X * x.X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · funext j
      show x.X.trace * y.v j - y.X.trace * x.v j = 0
      simp [hx0, hy0]
  · intro ξ hξ
    let S : Submodule ℂ (AmbientLie ℂ m r) :=
      Submodule.span ℂ {z | ∃ x ∈ lAlg, ∃ y ∈ lAlg, z = ⁅x, y⁆}
    have hbr_mem : ∀ p q, p ∈ perfectIdeal ℂ m r → q ∈ perfectIdeal ℂ m r → ⁅p, q⁆ ∈ S := by
      intro p q hp hq
      rcases hsurj p hp with ⟨x, hx, hxp⟩
      rcases hsurj q hq with ⟨y, hy, hyq⟩
      have heq : ⁅p, q⁆ = ⁅x, y⁆ := by
        rw [PerfectSeparation.bracket_prAb_eq (hl hx) (hl hy), hxp, hyq]
      rw [heq]
      exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    have hH_mem : PerfectSeparation.lieH m r ∈ S := by
      rw [← PerfectSeparation.bracket_E_F]
      exact hbr_mem _ _ (PerfectSeparation.lieE_mem m r) (PerfectSeparation.lieF_mem m r)
    have hE_mem : PerfectSeparation.lieE m r ∈ S := by
      have h := hbr_mem _ _ (PerfectSeparation.lieH_mem m r) (PerfectSeparation.lieE_mem m r)
      rw [PerfectSeparation.bracket_H_E] at h
      have hsm := S.smul_mem ((2 : ℂ)⁻¹) h
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hsm
    have hF_mem : PerfectSeparation.lieF m r ∈ S := by
      have h := hbr_mem _ _ (PerfectSeparation.lieH_mem m r) (PerfectSeparation.lieF_mem m r)
      rw [PerfectSeparation.bracket_H_F] at h
      have hsm := S.smul_mem ((-2 : ℂ)⁻¹) h
      have hne : (-2 : ℂ) ≠ 0 := by norm_num
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
    have hPlus_mem : PerfectSeparation.vecPlus (r := r) ξ.u ∈ S := by
      rw [← PerfectSeparation.bracket_H_vecPlus]
      exact hbr_mem _ _ (PerfectSeparation.lieH_mem m r) (PerfectSeparation.vecPlus_mem ξ.u)
    have hMinus_mem : PerfectSeparation.vecMinus (r := r) ξ.u ∈ S := by
      have h := hbr_mem _ _ (PerfectSeparation.lieH_mem m r) (PerfectSeparation.vecMinus_mem ξ.u)
      rw [PerfectSeparation.bracket_H_vecMinus] at h
      simpa using S.neg_mem h
    have hdecomp : ξ =
        ξ.X 0 0 • PerfectSeparation.lieH m r +
        ξ.X 0 1 • PerfectSeparation.lieE m r +
        ξ.X 1 0 • PerfectSeparation.lieF m r +
        PerfectSeparation.vecPlus (r := r) ξ.u +
        PerfectSeparation.vecMinus (r := r) ξ.u := by
      rcases hξ with ⟨htr, hv⟩
      have htr' : ξ.X 0 0 + ξ.X 1 1 = 0 := by
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
      ext : 1
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [PerfectSeparation.lieH, PerfectSeparation.lieE, PerfectSeparation.lieF,
            PerfectSeparation.matH, PerfectSeparation.matE, PerfectSeparation.matF,
            PerfectSeparation.vecPlus, PerfectSeparation.vecMinus]
        linear_combination htr'
      · funext i k
        fin_cases k <;>
          simp [PerfectSeparation.lieH, PerfectSeparation.lieE, PerfectSeparation.lieF,
            PerfectSeparation.vecPlus, PerfectSeparation.vecMinus]
      · funext j
        have hvj : ξ.v j = 0 := congrFun hv j
        simp [hvj, PerfectSeparation.lieH, PerfectSeparation.lieE, PerfectSeparation.lieF,
          PerfectSeparation.vecPlus, PerfectSeparation.vecMinus]
    rw [hdecomp]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem _ hH_mem) (S.smul_mem _ hE_mem)) (S.smul_mem _ hF_mem)) hPlus_mem) hMinus_mem

/-- **C07 (§3.3 Exact Full Differential Rank):** -/
theorem exact_full_differential_rank {m r : ℕ}
    (Ax : Submodule ℂ (AmbientLie ℂ m r))
    (hker : (perfectIdeal ℂ m r : Submodule ℂ (AmbientLie ℂ m r)) ≤ Ax)
    (htor : Module.finrank ℂ (Submodule.map (dPiTor m r).toLinearMap Ax) = 1 + r) :
    LinearMap.ker (dPiTor m r).toLinearMap = (perfectIdeal ℂ m r : Submodule ℂ (AmbientLie ℂ m r)) ∧
    Module.finrank ℂ (perfectIdeal ℂ m r : Submodule ℂ (AmbientLie ℂ m r)) = 3 + 2 * m ∧
    Module.finrank ℂ Ax = 4 + 2 * m + r := by
  have hker_eq : LinearMap.ker (dPiTor m r).toLinearMap =
      (perfectIdeal ℂ m r : Submodule ℂ (AmbientLie ℂ m r)) := by
    ext ξ
    simp only [LinearMap.mem_ker, dPiTor]
    constructor
    · intro h
      have h1 : ξ.X.trace = 0 := congrArg ToricLie.t h
      have h2 : ξ.v = 0 := congrArg ToricLie.v h
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      ext : 1
      · exact h1
      · exact h2
  have hdim_p : Module.finrank ℂ (perfectIdeal ℂ m r : Submodule ℂ (AmbientLie ℂ m r)) = 3 + 2 * m := by
    rw [(PerfectSeparation.perfectIdealEquiv m r).finrank_eq]
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [mul_comm]
  refine ⟨hker_eq, hdim_p, ?_⟩
  let f : Ax →ₗ[ℂ] ToricLie ℂ r := (dPiTor m r).toLinearMap.domRestrict Ax
  have hrange : LinearMap.range f = Submodule.map (dPiTor m r).toLinearMap Ax := by
    ext y
    simp [f]
  have hker_f : LinearMap.ker f ≃ₗ[ℂ] (perfectIdeal ℂ m r : Submodule ℂ (AmbientLie ℂ m r)) :=
    { toFun := fun x => ⟨x.1.1, by
        rw [← hker_eq]
        exact x.2⟩
      invFun := fun y => ⟨⟨y.1, hker y.2⟩, by
        change (dPiTor m r).toLinearMap y.1 = 0
        rw [← LinearMap.mem_ker, hker_eq]
        exact y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin_amb : FiniteDimensional ℂ (AmbientLie ℂ m r) := by
    let e : AmbientLie ℂ m r ≃ₗ[ℂ]
        (Matrix (Fin 2) (Fin 2) ℂ) × ((Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
      { toFun := fun ξ => (ξ.X, (ξ.u, ξ.v))
        invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.symm.finiteDimensional
  have : FiniteDimensional ℂ Ax := inferInstance
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, htor, hker_f.finrank_eq, hdim_p] at hrn
  omega

end EllipticSchanuel
