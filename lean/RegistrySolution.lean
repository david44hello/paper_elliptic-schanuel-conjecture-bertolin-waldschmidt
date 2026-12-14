-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Proof of pure Legendre monodromy, SL₂(ℚ) Schur-cocycle splitting, and perfect-derived separation

Self-contained pure-Mathlib proof (zero custom definitions, zero custom
interface structures, zero custom axioms) of
`LegendreMonodromy.legendre_monodromy_schur_splitting_and_perfect_separation`,
formalizing the group-theoretic, representation-theoretic, Lie-algebraic, and
abelian-group core of Section 3 (Lemma 3.1 lines 449–459, Lemma 3.3 algebraic
core lines 510–524, and Section 3.3 perfect-derived separation & full
differential rank lines 533–537, 543, and 553–555; public `v1.01` TeX
`elliptic_schanuel_bertolin_waldschmidt_v1.01.tex` at `main` commit
`468b14a5a96c3e29cf5920910bf21a97745b62a5`) of *The Elliptic Schanuel
Conjecture Holds, Completing All Seven Bertolin–Waldschmidt Conjectures*.
-/

@[expose] public section

namespace LegendreMonodromy

open scoped BigOperators

private lemma sl2_unip_gen (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g ∈ Subgroup.closure
      ({u : Matrix.SpecialLinearGroup (Fin 2) ℂ |
          ∃ t : ℂ, (u : Matrix (Fin 2) (Fin 2) ℂ) = !![1, t; 0, 1]} ∪
       {l : Matrix.SpecialLinearGroup (Fin 2) ℂ |
          ∃ t : ℂ, (l : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; t, 1]}) := by
  let unipGen : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
    Subgroup.closure
      ({u : Matrix.SpecialLinearGroup (Fin 2) ℂ |
          ∃ t : ℂ, (u : Matrix (Fin 2) (Fin 2) ℂ) = !![1, t; 0, 1]} ∪
       {l : Matrix.SpecialLinearGroup (Fin 2) ℂ |
          ∃ t : ℂ, (l : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; t, 1]})
  let uMat : ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    fun t => ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩
  let lMat : ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    fun t => ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
  have huMem : ∀ t : ℂ, uMat t ∈ unipGen := fun t => Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have hlMem : ∀ t : ℂ, lMat t ∈ unipGen := fun t => Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  have hofC : ∀ (h : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 → h ∈ unipGen := by
    intro h hc
    set a := (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set b := (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    set c := (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    set d := (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have hdet : a * d - b * c = 1 := by
      have hp := h.prop
      rw [Matrix.det_fin_two] at hp
      exact hp
    have hfact : h = uMat ((a - 1) / c) * lMat c * uMat ((d - 1) / c) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two]
      · change a = 1 + (a - 1) / c * c
        field_simp [hc]; ring
      · change b = (1 + (a - 1) / c * c) * ((d - 1) / c) + (a - 1) / c
        field_simp [hc]; linear_combination -hdet
      · rfl
      · change d = c * ((d - 1) / c) + 1
        field_simp [hc]; ring
    rw [hfact]
    exact unipGen.mul_mem (unipGen.mul_mem (huMem _) (hlMem _)) (huMem _)
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0
  · exact hofC g hc
  · push Not at hc
    set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have hdet : a * d = 1 := by
      have hp := g.prop
      simp only [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hp
      exact hp
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    let w : Matrix.SpecialLinearGroup (Fin 2) ℂ := uMat 1 * lMat (-1) * uMat 1
    have hwMem : w ∈ unipGen :=
      unipGen.mul_mem (unipGen.mul_mem (huMem 1) (hlMem (-1))) (huMem 1)
    have hwgC : ((w * g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
      have hwMat : (w : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
        dsimp only [w]
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hval : ((w * g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -a := by
        rw [Matrix.SpecialLinearGroup.coe_mul, hwMat]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hc, a]
      rw [hval]
      exact neg_ne_zero.mpr ha
    have hwgMem : w * g ∈ unipGen := hofC (w * g) hwgC
    have hgEq : g = w⁻¹ * (w * g) := by simp
    rw [hgEq]
    exact unipGen.mul_mem (unipGen.inv_mem hwMem) hwgMem

private lemma exists_annihilating_row {m : ℕ} (U : Submodule ℚ (Fin m → Fin 2 → ℚ))
    (hinv : ∀ (a : Matrix.SpecialLinearGroup (Fin 2) ℚ) (u : Fin m → Fin 2 → ℚ),
      u ∈ U → (fun i => (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) ∈ U)
    (hproper : U ≠ ⊤) :
    ∃ d : Fin m → ℤ, (∃ i₀ : Fin m, d i₀ ≠ 0) ∧
      ∀ u ∈ U, ∑ i : Fin m, (d i : ℚ) • u i = 0 := by
  let slE1 : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let slF1 : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  let slW : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  let emb0 : (Fin m → ℚ) →ₗ[ℚ] (Fin m → Fin 2 → ℚ) :=
    { toFun := fun c i => ![c i, 0]
      map_add' := fun c₁ c₂ => by funext i k; fin_cases k <;> simp
      map_smul' := fun r c => by funext i k; fin_cases k <;> simp }
  let V0 : Submodule ℚ (Fin m → ℚ) := U.comap emb0
  have hV0_ne_top : V0 ≠ ⊤ := by
    intro htop
    apply hproper
    rw [eq_top_iff]
    intro u _
    have hu0 : emb0 (fun i => u i 0) ∈ U := by
      have : (fun i => u i 0) ∈ V0 := by rw [htop]; trivial
      exact this
    have hu1 : emb0 (fun i => u i 1) ∈ U := by
      have : (fun i => u i 1) ∈ V0 := by rw [htop]; trivial
      exact this
    have hWu1 : (fun i => (slW : Matrix (Fin 2) (Fin 2) ℚ).mulVec (emb0 (fun j => u j 1) i)) ∈ U :=
      hinv slW _ hu1
    have hsum : emb0 (fun i => u i 0) +
        (fun i => (slW : Matrix (Fin 2) (Fin 2) ℚ).mulVec (emb0 (fun j => u j 1) i)) = u := by
      funext i k
      fin_cases k <;> simp [emb0, slW]
    rw [← hsum]
    exact U.add_mem hu0 hWu1
  obtain ⟨φ, hφ_ne, hφ_ker⟩ : ∃ φ : (Fin m → ℚ) →ₗ[ℚ] ℚ, φ ≠ 0 ∧ V0 ≤ LinearMap.ker φ := by
    obtain ⟨x, hx⟩ : ∃ x : Fin m → ℚ, x ∉ V0 := by
      by_contra hall
      push Not at hall
      exact hV0_ne_top (eq_top_iff.mpr fun y _ => hall y)
    have hqx : V0.mkQ x ≠ 0 := fun h0 => hx ((Submodule.Quotient.mk_eq_zero V0).mp h0)
    let bQ := Module.Free.chooseBasis ℚ ((Fin m → ℚ) ⧸ V0)
    have hrepr : bQ.repr (V0.mkQ x) ≠ 0 := fun h0 =>
      hqx (bQ.repr.injective (by rw [h0, map_zero]))
    obtain ⟨k, hk⟩ : ∃ k, bQ.repr (V0.mkQ x) k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrepr (Finsupp.ext hall)
    let ψk : ((Fin m → ℚ) ⧸ V0) →ₗ[ℚ] ℚ := (Finsupp.lapply k).comp bQ.repr.toLinearMap
    refine ⟨ψk.comp V0.mkQ, ?_, ?_⟩
    · intro hzero
      exact hk (LinearMap.congr_fun hzero x)
    · intro y hy
      simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero V0).mpr hy]
  let q : Fin m → ℚ := fun i => φ (Pi.single i 1)
  have hφ_apply : ∀ c : Fin m → ℚ, φ c = ∑ i : Fin m, q i * c i := by
    intro c
    have hc : c = ∑ i : Fin m, c i • Pi.single i (1 : ℚ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hq_ne : ∃ i₀ : Fin m, q i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ_ne
    exact LinearMap.ext fun c => by rw [hφ_apply]; simp [hall]
  let D : ℕ := ∏ i : Fin m, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  let d : Fin m → ℤ := fun i => ((D / (q i).den : ℕ) : ℤ) * (q i).num
  have hd_cast : ∀ i : Fin m, (d i : ℚ) = (D : ℚ) * q i := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : (D / (q i).den) * (q i).den = D := Nat.div_mul_cancel hdvd
    have hmul_q : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul
    have hnum : ((q i).num : ℚ) = q i * ((q i).den : ℚ) := (Rat.mul_den_eq_num (q i)).symm
    dsimp only [d]
    push_cast
    rw [hnum]
    calc
      ((D / (q i).den : ℕ) : ℚ) * (q i * ((q i).den : ℚ))
          = (((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) * q i := by ring
      _ = (D : ℚ) * q i := by rw [hmul_q]
  refine ⟨d, ?_, ?_⟩
  · rcases hq_ne with ⟨i₀, hi₀⟩
    refine ⟨i₀, ?_⟩
    intro h0
    have h1 : (D : ℚ) * q i₀ = 0 := by rw [← hd_cast i₀, h0]; simp
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos)
    exact hi₀ ((mul_eq_zero.mp h1).resolve_left hD0)
  · intro u hu
    have hu1_V0 : (fun i => u i 1) ∈ V0 := by
      have hE := U.sub_mem (hinv slE1 u hu) hu
      have heq : emb0 (fun i => u i 1) =
          (fun i => (slE1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) - u := by
        funext i k
        fin_cases k <;> simp [emb0, slE1, dotProduct, Fin.sum_univ_two]
      change emb0 (fun i => u i 1) ∈ U
      rw [heq]
      exact hE
    have hu0_V0 : (fun i => u i 0) ∈ V0 := by
      have hF := U.sub_mem (hinv slF1 u hu) hu
      have hWF := hinv slW⁻¹ _ hF
      have hWinv : ((slW⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
          !![0, 1; -1, 0] := by
        rw [Matrix.SpecialLinearGroup.coe_inv]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [slW, Matrix.adjugate_fin_two]
      have heq : emb0 (fun i => u i 0) =
          fun i => ((slW⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec
            (((fun j => (slF1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u j)) - u) i) := by
        funext i k
        rw [hWinv]
        fin_cases k <;>
          simp [emb0, slF1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change emb0 (fun i => u i 0) ∈ U
      rw [heq]
      exact hWF
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsum_eq : ∑ i : Fin m, (d i : ℚ) * u i k = (D : ℚ) * φ (fun i => u i k) := by
      rw [hφ_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd_cast i, mul_assoc]
    rw [hsum_eq]
    fin_cases k
    · have hker0 : φ (fun i => u i 0) = 0 := LinearMap.mem_ker.mp (hφ_ker hu0_V0)
      change (D : ℚ) * φ (fun i => u i 0) = 0
      rw [hker0, mul_zero]
    · have hker1 : φ (fun i => u i 1) = 0 := LinearMap.mem_ker.mp (hφ_ker hu1_V0)
      change (D : ℚ) * φ (fun i => u i 1) = 0
      rw [hker1, mul_zero]

private lemma torsion_of_forall_two_pow_dvd {MW : Type*} [AddCommGroup MW] [AddGroup.FG MW]
    (Q : MW) (hdiv : ∀ n : ℕ, ∃ Qn : MW, (2 ^ n) • Qn = Q) :
    ∃ M : ℕ, 0 < M ∧ M • Q = 0 := by
  have : Module.Finite ℤ MW := by
    rw [Module.Finite.iff_addGroup_fg]
    infer_instance
  let T : Submodule ℤ MW := Submodule.torsion ℤ MW
  let F := MW ⧸ T
  have : Module.Finite ℤ F := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have : Module.IsTorsionFree ℤ F := inferInstance
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ F
  have hq0 : T.mkQ Q = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext j
    simp only [Finsupp.zero_apply]
    set z : ℤ := b.repr (T.mkQ Q) j
    by_contra hz0
    rcases hdiv (z.natAbs + 1) with ⟨Qn, hQn⟩
    have hpow : ((2 ^ (z.natAbs + 1) : ℕ) : ℤ) * (b.repr (T.mkQ Qn) j) = z := by
      have h1 : b.repr (T.mkQ ((2 ^ (z.natAbs + 1)) • Qn)) j = z := by rw [hQn]
      have h2 : T.mkQ ((2 ^ (z.natAbs + 1)) • Qn) = ((2 ^ (z.natAbs + 1) : ℕ) : ℤ) • T.mkQ Qn := by
        rw [map_nsmul, natCast_zsmul]
      rw [h2, map_zsmul] at h1
      simpa [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using h1
    have hdvd : (2 ^ (z.natAbs + 1) : ℕ) ∣ z.natAbs := by
      have hnat : ((2 ^ (z.natAbs + 1) : ℕ) * (b.repr (T.mkQ Qn) j).natAbs) = z.natAbs := by
        have h := congrArg Int.natAbs hpow
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
      exact ⟨(b.repr (T.mkQ Qn) j).natAbs, hnat.symm⟩
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    have hle : 2 ^ (z.natAbs + 1) ≤ z.natAbs := Nat.le_of_dvd hpos hdvd
    have hlt : z.natAbs < 2 ^ (z.natAbs + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    omega
  have hQmem : Q ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hq0
  rcases hQmem with ⟨⟨a, ha⟩, haQ⟩
  change a • Q = 0 at haQ
  have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
  by_cases hpos : 0 ≤ a
  · have hcast : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hpos
    rw [← natCast_zsmul, hcast, haQ]
  · have hcast : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos)
    rw [← natCast_zsmul, hcast, neg_smul, haQ, neg_zero]

/-- Unified pure-Mathlib algebraic core of Section 3 (Lemma 3.1, Lemma 3.3
algebraic core, and Section 3.3 perfect-derived separation & full differential
rank):
1. Mod-4 congruence & `-I₂ ∉ ⟨U₀, U₁⟩`, polynomial density of `2 ν ℤ`,
   unipotent generation of `SL₂(ℂ)`, and `E, F, [E, F]` span of `sl₂(ℂ)`;
2. Proper `SL₂(ℚ)`-invariant subspace annihilator `d ∈ ℤᵐ \ {0}`, splitting of
   every `1`-cocycle `SL₂(ℚ) → ℚ²` with integral clearing `a w + N • c a = w`,
   and `AddGroup.FG` `2^n`-divisibility ⇒ torsion;
3. Perfect-derived separation `[l, l] = p ⊕ 0` in `gl₂(ℂ) ⋉ ((ℂ²)ᵐ ⊕ ℂʳ)`,
   `dim_ℂ(p ⊕ 0) = 3 + 2m`, and exact full differential rank `4 + 2m + r`. -/
theorem legendre_monodromy_schur_splitting_and_perfect_separation :
    -- Part (1): Pure Legendre monodromy algebraic core (Lemma 3.1, lines 449–459)
    ((∀ u₀ u₁ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (u₀ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] →
        (u₁ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] →
        (∀ g ∈ Subgroup.closure ({u₀, u₁} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
          (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 % 4 = 1 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 % 4 = 1 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 % 2 = 0 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 % 2 = 0) ∧
        ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∉
          Subgroup.closure ({u₀, u₁} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) ∧
      (∀ (ν : ℕ), 0 < ν → ∀ (P : Polynomial ℂ),
        (∀ k : ℤ, P.eval ((2 * (ν : ℤ) * k : ℤ) : ℂ) = 0) → P = 0) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ),
        g ∈ Subgroup.closure
          ({u : Matrix.SpecialLinearGroup (Fin 2) ℂ |
              ∃ t : ℂ, (u : Matrix (Fin 2) (Fin 2) ℂ) = !![1, t; 0, 1]} ∪
           {l : Matrix.SpecialLinearGroup (Fin 2) ℂ |
              ∃ t : ℂ, (l : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; t, 1]})) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 →
        ∃ a b c : ℂ,
          X = a • !![0, 1; 0, 0] + b • !![0, 0; 1, 0] +
            c • (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]))) ∧
    -- Part (2): SL₂(ℚ) Schur annihilator, H¹(SL₂(ℚ), ℚ²) = 0 with clearing, and divisibility by every 2^n implies torsion
    ((∀ {m : ℕ} (U : Submodule ℚ (Fin m → Fin 2 → ℚ)),
        (∀ (a : Matrix.SpecialLinearGroup (Fin 2) ℚ) (u : Fin m → Fin 2 → ℚ),
          u ∈ U → (fun i => (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) ∈ U) →
        U ≠ ⊤ →
        ∃ d : Fin m → ℤ, (∃ i₀ : Fin m, d i₀ ≠ 0) ∧
          ∀ u ∈ U, ∑ i : Fin m, (d i : ℚ) • u i = 0) ∧
      (∀ (c : Matrix.SpecialLinearGroup (Fin 2) ℚ → (Fin 2 → ℚ)),
        (∀ a₁ a₂, c (a₁ * a₂) = c a₁ + (a₁ : Matrix (Fin 2) (Fin 2) ℚ).mulVec (c a₂)) →
        (∃ v : Fin 2 → ℚ, ∀ a : Matrix.SpecialLinearGroup (Fin 2) ℚ,
          (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec v + c a = v) ∧
        (∃ (N : ℕ) (w : Fin 2 → ℤ), 0 < N ∧
          ∀ a : Matrix.SpecialLinearGroup (Fin 2) ℚ,
            (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (fun k => (w k : ℚ)) +
              (N : ℚ) • c a = fun k => (w k : ℚ))) ∧
      (∀ {MW : Type*} [AddCommGroup MW] [AddGroup.FG MW] (Q : MW),
        (∀ n : ℕ, ∃ Qn : MW, (2 ^ n) • Qn = Q) →
        ∃ M : ℕ, 0 < M ∧ M • Q = 0)) ∧
    -- Part (3): Perfect-derived separation [l, l] = p ⊕ 0 and exact full differential rank
    (∀ (m r : ℕ),
      let bracket :
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
        fun ξ η =>
          (ξ.1 * η.1 - η.1 * ξ.1,
           fun i => ξ.1.mulVec (η.2.1 i) - η.1.mulVec (ξ.2.1 i),
           fun j => ξ.1.trace * η.2.2 j - η.1.trace * ξ.2.2 j)
      let dPiTor :
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →ₗ[ℂ]
          (ℂ × (Fin r → ℂ)) :=
        LinearMap.prod
          ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp
            (LinearMap.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((Fin m → Fin 2 → ℂ) × (Fin r → ℂ))))
          ((LinearMap.snd ℂ (Fin m → Fin 2 → ℂ) (Fin r → ℂ)).comp
            (LinearMap.snd ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((Fin m → Fin 2 → ℂ) × (Fin r → ℂ))))
      let pIdeal : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
        LinearMap.ker dPiTor
      (∀ (l : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ))),
        (∀ ξ ∈ l, ξ.1.trace = 0) →
        (∀ X : Matrix (Fin 2) (Fin 2) ℂ, ∀ u : Fin m → Fin 2 → ℂ,
          X.trace = 0 → ∃ v : Fin r → ℂ, (X, u, v) ∈ l) →
        (∀ ξ ∈ l, ∀ η ∈ l, bracket ξ η ∈ pIdeal) ∧
        (∀ ζ ∈ pIdeal, ζ ∈ Submodule.span ℂ {z | ∃ ξ ∈ l, ∃ η ∈ l, z = bracket ξ η})) ∧
      Module.finrank ℂ pIdeal = 3 + 2 * m ∧
      (∀ (Ax : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ))),
        pIdeal ≤ Ax →
        Module.finrank ℂ (Submodule.map dPiTor Ax) = 1 + r →
        Module.finrank ℂ Ax = 4 + 2 * m + r)) := by
  refine ⟨⟨?_, ?_, sl2_unip_gen, ?_⟩, ⟨exists_annihilating_row, ?_, torsion_of_forall_two_pow_dvd⟩, ?_⟩
  · -- Part (1a): Mod-4 / mod-2 congruence and -I₂ ∉ ⟨u₀, u₁⟩
    intro u₀ u₁ hu₀ hu₁
    let gamma2Plus : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
      { carrier := {g |
          (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 % 4 = 1 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 % 4 = 1 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 % 2 = 0 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 % 2 = 0}
        one_mem' := by decide
        mul_mem' := by
          intro a b ha hb
          rcases ha with ⟨ha00, ha11, ha01, ha10⟩
          rcases hb with ⟨hb00, hb11, hb01, hb10⟩
          have hm : ∀ i j, ((a * b : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j =
              (a : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (b : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
              (a : Matrix (Fin 2) (Fin 2) ℤ) i 1 * (b : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
            intro i j
            simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          obtain ⟨ka01, hka01⟩ := Int.dvd_of_emod_eq_zero ha01
          obtain ⟨ka10, hka10⟩ := Int.dvd_of_emod_eq_zero ha10
          obtain ⟨kb01, hkb01⟩ := Int.dvd_of_emod_eq_zero hb01
          obtain ⟨kb10, hkb10⟩ := Int.dvd_of_emod_eq_zero hb10
          have hmod4 : ∀ x y p q : ℤ, x % 4 = 1 → y % 4 = 1 → (x * y + (2 * p) * (2 * q)) % 4 = 1 := by
            intro x y p q hx hy
            rw [Int.add_emod, Int.mul_emod, hx, hy]
            have h4 : (2 * p) * (2 * q) = 4 * (p * q) := by ring
            rw [h4, Int.mul_emod_right]; norm_num
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hm, hka01, hkb10]; exact hmod4 _ _ _ _ ha00 hb00
          · rw [hm, hka10, hkb01, add_comm]; exact hmod4 _ _ _ _ ha11 hb11
          · rw [hm, hka01, hkb01]
            have : (a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (2 * kb01) +
                (2 * ka01) * (b : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
                2 * ((a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * kb01 +
                     ka01 * (b : Matrix (Fin 2) (Fin 2) ℤ) 1 1) := by ring
            rw [this]; exact Int.mul_emod_right 2 _
          · rw [hm, hka10, hkb10]
            have : (2 * ka10) * (b : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
                (a : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (2 * kb10) =
                2 * (ka10 * (b : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
                     (a : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * kb10) := by ring
            rw [this]; exact Int.mul_emod_right 2 _
        inv_mem' := by
          intro a ha
          rcases ha with ⟨ha00, ha11, ha01, ha10⟩
          have hinv : (a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 =
              !![(a : Matrix (Fin 2) (Fin 2) ℤ) 1 1, -(a : Matrix (Fin 2) (Fin 2) ℤ) 0 1;
                 -(a : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (a : Matrix (Fin 2) (Fin 2) ℤ) 0 0] := by
            rw [Matrix.SpecialLinearGroup.coe_inv]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hinv] <;> omega }
    have hle : Subgroup.closure ({u₀, u₁} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ≤ gamma2Plus := by
      rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · change _ ∧ _ ∧ _ ∧ _
        simp [hu₀]
      · change _ ∧ _ ∧ _ ∧ _
        simp [hu₁]
    refine ⟨fun g hg => hle hg, ?_⟩
    intro hneg
    have hmem := hle hneg
    have h00 : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 := by
      change (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = -1
      simp
    have h1 := hmem.1
    rw [h00] at h1
    norm_num at h1
  · -- Part (1b): Polynomial Zariski density of {2 ν k : k ∈ ℤ}
    intro ν hν P hP
    by_contra hP0
    have hfin : {z : ℂ | P.IsRoot z}.Finite := P.finite_setOfPred_isRoot hP0
    let f : ℤ → ℂ := fun k => ((2 * (ν : ℤ) * k : ℤ) : ℂ)
    have hinj : Function.Injective f := by
      intro k₁ k₂ hk
      have h1 : (2 * (ν : ℤ) * k₁ : ℤ) = 2 * (ν : ℤ) * k₂ := Int.cast_inj.mp hk
      have h2ν : (2 * (ν : ℤ)) ≠ 0 := by omega
      exact mul_left_cancel₀ h2ν h1
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
    have hsub : Set.range f ⊆ {z : ℂ | P.IsRoot z} := by
      rintro z ⟨k, rfl⟩
      exact hP k
    exact hinf (hfin.subset hsub)
  · -- Part (1d): E, F, [E, F] span sl₂(ℂ)
    intro X htr
    have htr' : X 0 0 + X 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    refine ⟨X 0 1, X 1 0, X 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination htr'
  · -- Part (2b): H¹(SL₂(ℚ), ℚ²) = 0 via central -I₂ and integral denominator clearing
    intro c hc
    let v : Fin 2 → ℚ := (2 : ℚ)⁻¹ • c (-1)
    have hv : ∀ a : Matrix.SpecialLinearGroup (Fin 2) ℚ,
        (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec v + c a = v := by
      intro a
      have hcomm : a * (-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ) =
          (-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ) * a := by
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        change (a : Matrix (Fin 2) (Fin 2) ℚ) * -(1 : Matrix (Fin 2) (Fin 2) ℚ) =
          -(1 : Matrix (Fin 2) (Fin 2) ℚ) * (a : Matrix (Fin 2) (Fin 2) ℚ)
        simp
      have h1 := hc a (-1)
      have h2 := hc (-1) a
      rw [hcomm] at h1
      have hneg_mulVec :
          (((-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)).mulVec (c a) =
          -c a := by
        change (-(1 : Matrix (Fin 2) (Fin 2) ℚ)).mulVec (c a) = -c a
        simp [Matrix.neg_mulVec]
      rw [hneg_mulVec] at h2
      have heq : c a + (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (c (-1)) = c (-1) + -c a :=
        h1.symm.trans h2
      funext k
      have hk := congrFun heq k
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, v] at hk ⊢
      have hsmul : (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec ((2 : ℚ)⁻¹ • c (-1)) k =
          (2 : ℚ)⁻¹ * (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (c (-1)) k := by
        rw [Matrix.mulVec_smul]; rfl
      rw [hsmul]
      linarith
    refine ⟨⟨v, hv⟩, ?_⟩
    let N : ℕ := (v 0).den * (v 1).den
    have hN_pos : 0 < N := Nat.mul_pos (v 0).pos (v 1).pos
    let w : Fin 2 → ℤ := fun k => ((N / (v k).den : ℕ) : ℤ) * (v k).num
    have hw_cast : ∀ k : Fin 2, (w k : ℚ) = (N : ℚ) * v k := by
      intro k
      have hdvd : (v k).den ∣ N := by
        fin_cases k
        · exact dvd_mul_right _ _
        · exact dvd_mul_left _ _
      have hmul : (N / (v k).den) * (v k).den = N := Nat.div_mul_cancel hdvd
      have hmul_q : ((N / (v k).den : ℕ) : ℚ) * ((v k).den : ℚ) = (N : ℚ) := by
        exact_mod_cast hmul
      have hnum : ((v k).num : ℚ) = v k * ((v k).den : ℚ) := (Rat.mul_den_eq_num (v k)).symm
      dsimp only [w]
      push_cast
      rw [hnum]
      calc ((N / (v k).den : ℕ) : ℚ) * (v k * ((v k).den : ℚ))
          = (((N / (v k).den : ℕ) : ℚ) * ((v k).den : ℚ)) * v k := by ring
        _ = (N : ℚ) * v k := by rw [hmul_q]
    refine ⟨N, w, hN_pos, fun a => ?_⟩
    have hw_eq : (fun k => (w k : ℚ)) = (N : ℚ) • v := by
      funext k; exact hw_cast k
    rw [hw_eq, Matrix.mulVec_smul, ← smul_add, hv a]
  · -- Part (3): Perfect-derived separation [l, l] = pIdeal and exact full differential rank
    intro m r
    dsimp only
    let bracket :
        (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →
        (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →
        (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
      fun ξ η =>
        (ξ.1 * η.1 - η.1 * ξ.1,
         fun i => ξ.1.mulVec (η.2.1 i) - η.1.mulVec (ξ.2.1 i),
         fun j => ξ.1.trace * η.2.2 j - η.1.trace * ξ.2.2 j)
    let dPiTor :
        (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →ₗ[ℂ]
        (ℂ × (Fin r → ℂ)) :=
      LinearMap.prod
        ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp
          (LinearMap.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((Fin m → Fin 2 → ℂ) × (Fin r → ℂ))))
        ((LinearMap.snd ℂ (Fin m → Fin 2 → ℂ) (Fin r → ℂ)).comp
          (LinearMap.snd ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((Fin m → Fin 2 → ℂ) × (Fin r → ℂ))))
    let pIdeal : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
      LinearMap.ker dPiTor
    have hmem_pIdeal : ∀ ξ : Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ),
        ξ ∈ pIdeal ↔ ξ.1.trace = 0 ∧ ξ.2.2 = 0 := by
      intro ξ
      change (ξ.1.trace, ξ.2.2) = (0, 0) ↔ ξ.1.trace = 0 ∧ ξ.2.2 = 0
      exact Prod.mk_eq_zero
    have hdim_p : Module.finrank ℂ pIdeal = 3 + 2 * m := by
      let eP : pIdeal ≃ₗ[ℂ] (Fin 3 → ℂ) × (Fin m → Fin 2 → ℂ) :=
        { toFun := fun ξ => (![ξ.1.1 0 0, ξ.1.1 0 1, ξ.1.1 1 0], ξ.1.2.1)
          invFun := fun p =>
            ⟨(!![p.1 0, p.1 1; p.1 2, -p.1 0], p.2, 0),
             (hmem_pIdeal _).mpr ⟨by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two], rfl⟩⟩
          left_inv := by
            rintro ⟨⟨X, u, v⟩, hp⟩
            rcases (hmem_pIdeal _).mp hp with ⟨htr, hv⟩
            have htr' : X 0 0 + X 1 1 = 0 := by
              simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
            apply Subtype.ext
            refine Prod.ext ?_ (Prod.ext rfl hv.symm)
            ext i j
            fin_cases i <;> fin_cases j <;> simp
            linear_combination -htr'
          right_inv := by
            rintro ⟨a, u⟩
            refine Prod.ext ?_ rfl
            ext i
            fin_cases i <;> simp
          map_add' := fun x y => by
            refine Prod.ext ?_ rfl
            ext i; fin_cases i <;> rfl
          map_smul' := fun c x => by
            refine Prod.ext ?_ rfl
            ext i; fin_cases i <;> rfl }
      rw [eP.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      simp [mul_comm]
    refine ⟨?_, hdim_p, ?_⟩
    · intro l hl hsurj
      constructor
      · intro ξ hξ η hη
        rw [hmem_pIdeal]
        have hx0 := hl ξ hξ
        have hy0 := hl η hη
        refine ⟨?_, ?_⟩
        · show (ξ.1 * η.1 - η.1 * ξ.1).trace = 0
          rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
        · funext j
          show ξ.1.trace * η.2.2 j - η.1.trace * ξ.2.2 j = 0
          simp [hx0, hy0]
      · intro ζ hζ
        let S : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
          Submodule.span ℂ {z | ∃ ξ ∈ l, ∃ η ∈ l, z = bracket ξ η}
        have hbr_mem : ∀ X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ,
            ∀ u₁ u₂ : Fin m → Fin 2 → ℂ,
            X₁.trace = 0 → X₂.trace = 0 →
            bracket (X₁, u₁, 0) (X₂, u₂, 0) ∈ S := by
          intro X₁ X₂ u₁ u₂ hX₁ hX₂
          rcases hsurj X₁ u₁ hX₁ with ⟨v₁, hv₁⟩
          rcases hsurj X₂ u₂ hX₂ with ⟨v₂, hv₂⟩
          have heq : bracket (X₁, u₁, 0) (X₂, u₂, 0) = bracket (X₁, u₁, v₁) (X₂, u₂, v₂) := by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext j
            simp [bracket, hX₁, hX₂]
          rw [heq]
          exact Submodule.subset_span ⟨(X₁, u₁, v₁), hv₁, (X₂, u₂, v₂), hv₂, rfl⟩
        let matH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
        let matE : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
        let matF : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
        have htrH : matH.trace = 0 := by simp [matH, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        have htrE : matE.trace = 0 := by simp [matE, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        have htrF : matF.trace = 0 := by simp [matF, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        have htr0 : (0 : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by simp
        have hH_mem : ((matH, 0, 0) :
            Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) ∈ S := by
          have heq : bracket (matE, 0, 0) (matF, 0, 0) = (matH, 0, 0) := by
            refine Prod.ext ?_ (Prod.ext (by funext i k; simp [bracket]) (by funext j; simp [bracket]))
            ext i j; fin_cases i <;> fin_cases j <;> simp [bracket, matH, matE, matF]
          rw [← heq]
          exact hbr_mem matE matF 0 0 htrE htrF
        have hE_mem : ((matE, 0, 0) :
            Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) ∈ S := by
          have heq : bracket (matH, 0, 0) (matE, 0, 0) = (2 : ℂ) • (matE, 0, 0) := by
            refine Prod.ext ?_ (Prod.ext (by funext i k; simp [bracket]) (by funext j; simp [bracket]))
            ext i j; fin_cases i <;> fin_cases j <;> simp [bracket, matH, matE]; norm_num
          have h := hbr_mem matH matE 0 0 htrH htrE
          rw [heq] at h
          have hsm := S.smul_mem ((2 : ℂ)⁻¹) h
          rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hsm
        have hF_mem : ((matF, 0, 0) :
            Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) ∈ S := by
          have heq : bracket (matH, 0, 0) (matF, 0, 0) = (-2 : ℂ) • (matF, 0, 0) := by
            refine Prod.ext ?_ (Prod.ext (by funext i k; simp [bracket]) (by funext j; simp [bracket]))
            ext i j; fin_cases i <;> fin_cases j <;> simp [bracket, matH, matF]; norm_num
          have h := hbr_mem matH matF 0 0 htrH htrF
          rw [heq] at h
          have hsm := S.smul_mem ((-2 : ℂ)⁻¹) h
          have hne : (-2 : ℂ) ≠ 0 := by norm_num
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
        let uPlus : Fin m → Fin 2 → ℂ := fun i => ![ζ.2.1 i 0, 0]
        let uMinus : Fin m → Fin 2 → ℂ := fun i => ![0, ζ.2.1 i 1]
        have hPlus_mem : ((0, uPlus, 0) :
            Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) ∈ S := by
          have heq : bracket (matH, 0, 0) (0, uPlus, 0) = (0, uPlus, 0) := by
            refine Prod.ext (by simp [bracket]) (Prod.ext ?_ (by funext j; simp [bracket]))
            funext i k; fin_cases k <;> simp [bracket, matH, uPlus]
          rw [← heq]
          exact hbr_mem matH 0 0 uPlus htrH htr0
        have hMinus_mem : ((0, uMinus, 0) :
            Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) ∈ S := by
          have heq : bracket (matH, 0, 0) (0, uMinus, 0) = -((0, uMinus, 0) :
              Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) := by
            refine Prod.ext (by simp [bracket]) (Prod.ext ?_ (by funext j; simp [bracket]))
            funext i k; fin_cases k <;> simp [bracket, matH, uMinus]
          have h := hbr_mem matH 0 0 uMinus htrH htr0
          rw [heq] at h
          simpa using S.neg_mem h
        rcases (hmem_pIdeal ζ).mp hζ with ⟨htr, hv⟩
        have htr' : ζ.1 0 0 + ζ.1 1 1 = 0 := by
          simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
        have hdecomp : ζ =
            ζ.1 0 0 • (matH, 0, 0) +
            ζ.1 0 1 • (matE, 0, 0) +
            ζ.1 1 0 • (matF, 0, 0) +
            (0, uPlus, 0) +
            (0, uMinus, 0) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · ext i j
            fin_cases i <;> fin_cases j <;> simp [matH, matE, matF]
            linear_combination htr'
          · funext i k
            fin_cases k <;> simp [uPlus, uMinus]
          · funext j
            have hvj : ζ.2.2 j = 0 := congrFun hv j
            simp [hvj]
        rw [hdecomp]
        exact S.add_mem (S.add_mem (S.add_mem (S.add_mem
          (S.smul_mem _ hH_mem) (S.smul_mem _ hE_mem)) (S.smul_mem _ hF_mem)) hPlus_mem) hMinus_mem
    · intro Ax hker htor
      let f : Ax →ₗ[ℂ] (ℂ × (Fin r → ℂ)) := dPiTor.domRestrict Ax
      have hrange : LinearMap.range f = Submodule.map dPiTor Ax := by
        ext y; simp [f]
      have hker_f : LinearMap.ker f ≃ₗ[ℂ] pIdeal :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hker y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, htor, hker_f.finrank_eq, hdim_p] at hrn
      omega

end LegendreMonodromy
