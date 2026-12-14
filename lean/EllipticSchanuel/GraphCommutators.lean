/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.AmbientGroup

/-!
# Graph-Closure Maurer–Cartan Identity and Lie Commutator Inclusion (Lemma 3.2 Core)

Proves:
1. Left-invariance of the Maurer–Cartan form `Φ⁻¹ dΦ` under constant left multiplication
   `Φ ↦ g Φ`, and the graph-closure transformation identity
   `(Φ u⁻¹)⁻¹ d(Φ u⁻¹) = Ad(u)(Φ⁻¹ dΦ - u⁻¹ du)`.
2. The Lie-algebraic commutator chain: if `D ≤ Ax`, `l ≤ j`, and `[j, j] ⊆ D`,
   then `[l, l] ⊆ Ax`.
-/

@[expose] public section

namespace EllipticSchanuel

/-- **C04 (Lemma 3.2 Algebraic & Lie Core — Graph Closure Commutators):** -/
theorem lemma_3_2_graph_commutators {N m r : ℕ} :
    (∀ (g Φ u : Matrix.GeneralLinearGroup (Fin N) ℂ) (dΦ du : Matrix (Fin N) (Fin N) ℂ),
      let Φm : Matrix (Fin N) (Fin N) ℂ := Φ
      let Φinv : Matrix (Fin N) (Fin N) ℂ := (Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ)
      let um : Matrix (Fin N) (Fin N) ℂ := u
      let uinv : Matrix (Fin N) (Fin N) ℂ := (u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ)
      let gm : Matrix (Fin N) (Fin N) ℂ := g
      let ginv : Matrix (Fin N) (Fin N) ℂ := (g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ)
      (Φinv * ginv) * (gm * dΦ) = Φinv * dΦ ∧
      (um * Φinv) * (dΦ * uinv - Φm * uinv * du * uinv) =
        um * (Φinv * dΦ - uinv * du) * uinv) ∧
    (∀ (D jAlg lAlg : LieSubalgebra ℂ (AmbientLie ℂ m r))
       (Ax : Submodule ℂ (AmbientLie ℂ m r)),
      (D : Submodule ℂ (AmbientLie ℂ m r)) ≤ Ax →
      lAlg ≤ jAlg →
      (∀ x ∈ jAlg, ∀ y ∈ jAlg, ⁅x, y⁆ ∈ D) →
      ∀ x ∈ lAlg, ∀ y ∈ lAlg, ⁅x, y⁆ ∈ Ax) := by
  refine ⟨?_, ?_⟩
  · intro g Φ u dΦ du
    dsimp only
    have hg : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
        (g : Matrix (Fin N) (Fin N) ℂ) = 1 := Units.inv_mul g
    have hΦ : ((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
        (Φ : Matrix (Fin N) (Fin N) ℂ) = 1 := Units.inv_mul Φ
    constructor
    · calc
        ((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
            ((g : Matrix (Fin N) (Fin N) ℂ) * dΦ)
            = ((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
              ((((g⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
                (g : Matrix (Fin N) (Fin N) ℂ)) * dΦ) := by
              simp only [Matrix.mul_assoc]
        _ = ((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * dΦ := by
              rw [hg, Matrix.one_mul]
    · calc
        ((u : Matrix (Fin N) (Fin N) ℂ) *
            ((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) *
            (dΦ * ((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) -
              (Φ : Matrix (Fin N) (Fin N) ℂ) *
              ((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * du *
              ((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))
            = (u : Matrix (Fin N) (Fin N) ℂ) *
              (((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * dΦ) *
              ((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) -
              (u : Matrix (Fin N) (Fin N) ℂ) *
              ((((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
                (Φ : Matrix (Fin N) (Fin N) ℂ)) *
              (((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * du *
              ((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))) := by
              simp only [Matrix.mul_sub, Matrix.mul_assoc]
        _ = (u : Matrix (Fin N) (Fin N) ℂ) *
              (((Φ⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * dΦ -
               ((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * du) *
              ((u⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
              rw [hΦ, Matrix.one_mul]
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  · intro D jAlg lAlg Ax hD hl hj x hx y hy
    exact hD (hj x (hl hx) y (hl hy))

end EllipticSchanuel
