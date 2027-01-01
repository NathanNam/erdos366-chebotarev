import BM78Weight
import BM78Finish

namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}
open Erdos366.JointGate Erdos366.GuardShift 
open Erdos366.FreshGate (ambient)
variable {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ Δ : Ctx T P} {z H h δ : ℝ} {j : ∀ i, P i → ∀ b, Words F (d b)}

variable {ι : Type} [Fintype ι] {A : β → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {out : ∀ b, (ι → ℤ) → Words F (d b)}
    {φ : ∀ _ : α, (ι → ℤ) →+ RawRows F N}

variable {S : Shape} {q : List (Slot n)} 

def Bound (f : ℝ → Asymptotic u → Prop) (M L : ℝ) :=
  Curve f ∧ Growth f M L ∧
    (∀ x y p q, f x p → f y q → |Asymptotic.st q - Asymptotic.st p| ≤ L*|y-x|) ∧
    (∀ (g : ℝ → Asymptotic u → Prop) (Z R : ℝ), 0 ≤ Z → Curve g →
      Erdos366.GuardShift.Matches g f Z → Origin f R → Origin g (R - 2*L*Z))

/-- In source units use size = b e w. Both signs use the same
secant constant. The last implication isolates the two matching prices. -/
theorem secant {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (code : Codes g d out) (pad : Pads u g out φ) (hn : ∀ v, n v ≤ N v)
    (hh : 0 ≤ h) (q : List (Slot n)) :
    let W := 101/50 * J.mass * size F n
    Bound (request T tag ambient s code φ q h slope slopes) (W*h) (W*(levels S*δ)) := by
  intro W
  let f := request T tag ambient s code φ q h slope slopes
  let _ : ∀ b, Nonempty (A b) := fun b => ⟨(Equiv.ofBijective _ (code b)).symm 0⟩
  have cf : Curve f :=
    quote_curve T code a.2.1 a.2.2.1 hc (cross F N) φ (pick F N) q h slopes
  have e : weight tag F d ≤ W := weight_bound a hd ht r F
  have pos : 0 ≤ W := (weight_nonneg tag F d).trans e
  have l : 0 ≤ W*(levels S*δ) := by positivity
  have bound : Growth f (W*h) (W*(levels S*δ)) := by
    intro x p hp
    apply (growth T a hd ht r code pad hn hh q x p hp).trans
    exact Asymptotic.const_le.mpr (add_le_add (mul_le_mul_of_nonneg_right e hh)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity)) (abs_nonneg _)))
  exact ⟨cf,bound,fun _ _ _ _ p q => cf.lipschitz bound l p q,
    fun _ _ _ z b t m => return_bound b cf z t bound l m⟩

end
end Erdos366.SupplyGate
