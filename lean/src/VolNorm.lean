import VolDefect

/-! Entrywise approximation for the packet matrix at all embeddings.
Use the same hexagonal substitution and binomial dual weights as Inputs.HS2. -/
namespace Global366.SlotEnergy.Component.Inputs
open Filter Finset GainLink GainLink.Packet SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K} {D : Inputs x y P S L n}
  {F : ℕ → Plan x y n (counts D.marked) D.scalar} {X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ}

/-- The coefficients before substitution are already embedded in ℂ. -/
def idealRow (a : Coord n S → ℂ) : Coord n S → ℂ :=
  Sum.elim (fun j => ∑ i : Fin (n+1), a (.inl i) *
    entry n i.val j.val (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1))
    (fun s => a (.inr s))

def idealHS2 (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ) (τ : K →ₐ[ℚ] ℂ) : ℝ :=
  ∑ i, ∑ j, ‖idealRow (X τ i) j‖^2 / coordWeight j

theorem limit_row (h : ∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j)))
    (τ : K →ₐ[ℚ] ℂ) (i : P) (j : Coord n S) :
    Tendsto (fun l => euclideanRow ((F l).old i) τ j) atTop (𝓝 (idealRow (X τ i) j)) := by
  cases j with
  | inl j =>
    simp only [euclideanRow,idealRow,Sum.elim_inl]
    exact tendsto_finsetSum _ fun k _ => (h τ i (.inl k)).mul_const _
  | inr s => exact h τ i (.inr s)

theorem limit_HS (h : ∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j)))
    (τ : K →ₐ[ℚ] ℂ) :
    Tendsto (fun l => ({ D with flag := F l } : Inputs x y P S L n).HS2 τ) atTop (𝓝 (idealHS2 X τ)) := by
  unfold HS2 idealHS2
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((limit_row h τ i j).norm.pow 2).div_const (coordWeight j)

theorem eventually_HS {B : ℝ}
    (h : ∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j)))
    (hb : ∀ τ, idealHS2 X τ < B) :
    ∀ᶠ l in atTop, ∀ τ, ({ D with flag := F l } : Inputs x y P S L n).HS2 τ ≤ B := by
  apply eventually_all.mpr
  intro τ
  exact ((limit_HS h τ).eventually (gt_mem_nhds (hb τ))).mono fun _ ht => le_of_lt ht

/-- Testing the limiting operator on single coordinate vectors suffices. -/
theorem idealHS2_columns {Λ : ℝ} (τ : K →ₐ[ℚ] ℂ)
    (hop : ∀ w : Coord n S → ℂ, (∑ i, ‖∑ j, idealRow (X τ i) j * w j‖^2) ≤
      Λ^2 * dualSquare w) :
    idealHS2 X τ ≤ Fintype.card (Coord n S) * Λ^2 := by
  unfold idealHS2
  rw [sum_comm]
  calc
    _ ≤ ∑ _j : Coord n S, Λ^2 := by
      refine sum_le_sum fun j _ => ?_
      let w (k : Coord n S) : ℂ := if j = k then 1 else 0
      have hw (i : P) : (∑ k, idealRow (X τ i) k * w k) = idealRow (X τ i) j := by
        unfold w
        simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
      have hd : dualSquare w = coordWeight j := by
        rw [dualSquare_eq]
        unfold w
        simp only [apply_ite (fun z : ℂ => ‖z‖),norm_one,norm_zero,ite_pow,one_pow,
          zero_pow (by decide : 2 ≠ 0),mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
      rw [← sum_div]
      apply (div_le_iff₀ (coordWeight_pos j)).mpr
      simpa only [hw,hd] using hop w
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem eventually_polyHS {H Λ : ℝ} {m : ℕ}
    (h : ∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j)))
    (hop : ∀ τ, ∀ w : Coord n S → ℂ, (∑ i, ‖∑ j, idealRow (X τ i) j * w j‖^2) ≤
      Λ^2 * dualSquare w)
    (hsize : (Fintype.card (Coord n S) : ℝ) * Λ^2 < (H * (n:ℝ)^m)^2) :
    ∀ᶠ l in atTop, ∀ τ, ({ D with flag := F l } : Inputs x y P S L n).HS2 τ ≤ (H * (n:ℝ)^m)^2 :=
  eventually_HS h (fun τ => (idealHS2_columns τ (hop τ)).trans_lt hsize)

end
end Global366.SlotEnergy.Component.Inputs
#print axioms Global366.SlotEnergy.Component.Inputs.limit_row
#print axioms Global366.SlotEnergy.Component.Inputs.limit_HS
#print axioms Global366.SlotEnergy.Component.Inputs.eventually_HS
#print axioms Global366.SlotEnergy.Component.Inputs.idealHS2_columns
#print axioms Global366.SlotEnergy.Component.Inputs.eventually_polyHS
