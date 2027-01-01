import SK1158Power
import SK1158End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Real Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 44000
variable {A : Type} {I D : A → Type} {N : A → ℕ}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (W : ∀ a, Plan692 (I a) (D a) (N a))
    {X S : Type} {ι : S → Type} (Q ρ : ∀ s, ι s → ℝ)
    (m : S → ℝ) (α b κ δ M : ℝ)

def auxPay1158 (X : Type) : Var X ι → ℝ :=
  PowerPrice.extend X 0 (charges m α b 1)

def original1158 (X : Type) : Var X ι → ℝ :=
  PowerPrice.extend X (PowerPrice.wt Q b) (charges m α b δ)

/-- Restrict the two states in the actual joint trial to all its power
    and signal coordinates at once. -/
theorem states1158 (hb : 0 < b)
    (y : Layout1106 D N (Var X ι) n → ℝ) (f : Mark1106 D n → ℝ)
    (hy : ∀ j, y (aux1106 N j) = original1158 Q m α b δ X j) :
    let e := addFee1158 (D:=D) (N:=N) (n:=n) (auxPay1158 (ι:=ι) m α b X)
    let s := change1076 W (radiusP1158 (X:=X) ρ m α b) (P:=Mark1106 D n)
    let fee := fee1076 (D:=D) (N:=N) (J:=Var X ι) f
    (∀ j, state1075 y (s + b • e) κ b M (some (aux1106 N j)) =
      PowerPrice.extend X (PowerPrice.wt (PowerPrice.shift Q κ α ρ) b) (charges m α b δ) j) ∧
    (∀ j, (y + (-δ) • (fee + e)) (aux1106 N j) =
      PowerPrice.extend X (PowerPrice.wt Q b) 0 j) := by
  intro e s fee
  constructor
  · intro j
    change y (aux1106 N j) + (κ/b) * (radiusP1158 ρ m α b j +
      b * auxPay1158 (ι:=ι) m α b X j) = _
    rw [hy]
    cases j <;>
      simp only [original1158,auxPay1158,PowerPrice.extend,PowerPrice.wt,PowerPrice.shift,radiusP1158,
        charges,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply] <;>
      field_simp <;> ring
  · intro j
    change y (aux1106 N j) + -δ * (0 + auxPay1158 (ι:=ι) m α b X j) = _
    rw [hy]
    cases j <;> simp [original1158,auxPay1158,PowerPrice.extend,charges]

omit [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] in
theorem clean1158 (freq : ∀ a, ℕ → D a → ℝ) (t : A → ℝ) (H : ℝ)
    (f : Mark1106 D n → ℝ) (X : Type) :
    let y := common1076 (N:=N) freq t H b δ (original1158 Q m α b δ X) f
    let e := addFee1158 (D:=D) (N:=N) (n:=n) (auxPay1158 (ι:=ι) m α b X)
    let fee := fee1076 (D:=D) (N:=N) (J:=Var X ι) f
    y + (-δ) • (fee + e) =
      common1076 (N:=N) freq t H b 0 (PowerPrice.extend X (PowerPrice.wt Q b) 0) f := by
  intro y e fee
  funext j
  rcases j with ((j|j)|j)
  · change _ + -δ * ((0:ℝ) + 0) = _
    rw [add_zero,mul_zero,add_zero]
    rfl
  · change original1158 Q m α b δ X j + -δ * (0 + auxPay1158 (ι:=ι) m α b X j) = _
    change _ = PowerPrice.extend X (PowerPrice.wt Q b) 0 j
    cases j <;> simp [original1158,auxPay1158,PowerPrice.extend,charges]
  · change δ*f j + -δ*(f j+0) = 0*f j
    ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.auxPay1158
#print axioms Erdos366.Skeleton.Neutral.original1158
#print axioms Erdos366.Skeleton.Neutral.states1158
#print axioms Erdos366.Skeleton.Neutral.clean1158
