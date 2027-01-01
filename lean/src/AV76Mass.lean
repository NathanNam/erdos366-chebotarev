import AV76Budget


namespace Erdos366.Literal
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X ι β δ α : Type} {A : Env X} {I : Sector} {h : ℝ}
    {t : Tree β δ} {x : β → X → Vec ι} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P Q : α → Type} [∀ i, Finite (P i)]
    [∀ i, Nonempty (P i)] [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {f : ∀ i, P i → X} {j : ∀ i, Q i → P i}

def weightSum (x : β → X → Vec ι) : Tree β δ → ℝ
  | .leaf J n => J.mass * Real.log (Set.range (x n)).ncard
  | .node _ _ l r => weightSum x l + weightSum x r

theorem weighted_cost (x : β → X → Vec ι) (h : ℝ) (t : Tree β δ) :
    leafBudget x h t = h * weightSum x t := by
  induction t with
  | leaf J n =>
    rw [leafBudget,unitCost,Sector.width_const,weightSum]
    ring
  | node _ _ _ _ l r => rw [leafBudget,weightSum,l,r,mul_add]

/-- A postprocessing of the literal value can only reduce the increment.
No finite target assumption or additive structure is needed. -/
theorem image_bounds {U V : Type} (Γ : Ctx T P) (h : ℝ) (y : ∀ i, P i → U)
    (ρ : ∀ _ : α, U → V) :
    0 ≤ (raise Γ h (fun i => ρ i ∘ y i)).price - Γ.price ∧
    (raise Γ h (fun i => ρ i ∘ y i)).price - Γ.price ≤ (raise Γ h y).price - Γ.price := by
  refine ⟨sub_nonneg.mpr (Γ.price_le_more _),sub_le_sub ?_ le_rfl⟩
  exact Γ.price_more_mono (.of_forall fun i =>
    Body.tap_mono _ _ (fun _ _ e => congrArg (ρ i) e))

theorem reach {d : ℕ} {s b h : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (le : h ≤ s*b)
    (hd : 0 < d) : h ≤ s * (3^d * (b/3)) := by
  have u : (3:ℝ)^1 ≤ 3^d := pow_le_pow_right₀ (by norm_num) hd
  rw [pow_one] at u
  apply le.trans
  apply mul_le_mul_of_nonneg_left _ hs
  exact (show b = 3 * (b / 3) by ring).le.trans
    (mul_le_mul_of_nonneg_right u (by positivity))

end
end Erdos366.Literal
