import SK1492Models
import SK1492Used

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable [Fintype X] [Nonempty X] [IsGalois ℚ K]
    {U I J : Type} [Fintype U] [Fintype I] [Fintype J]
    (q : U → Pack1492 K A) (o : I → Past1492 K A) (W : J → Win K A)
    (B : J → Band) (H V : J → ℝ)
    (he : ∀ j (φ : K →+* ℂ) x, ‖φ (arg1492 (W j) x)‖ ≤ Real.exp (V j))

include he in
theorem realize1492 (T : Test K A) (hT : T.Taps) (κ : ℝ) (F : Finset (FinPlace K)) :
    let M := (∑ u, (q u).test) + (∑ i, (o i).test)
    let base := T + M + ∑ j, Test.win (W j) (B j) (H j)
    let top := T + M + ∑ j, Test.win (W j) (B j)
      (H j + max (κ * V j / (B j).lo) (κ * V j / (B j).hi))
    base.Covered F → ∃ b b' : Sheet1492 K,
      b.models base ∧ b'.models top ∧ b.admissible F ∧ below1492 b b' κ ∧
      aggregate1478 b.F κ explicit1486 = (∑ u, (q u).fee κ) ∧
      extraBill1492 b κ = (∑ i, (o i).fee κ) +
        ∑ j, κ * (W j).cut.I.mass * Real.log 5 / (B j).lo := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨a,z,hz⟩ := splitTaps1492 T hT
  intro M base top hc
  let r := assemble1492 q o W B H V he
  let f := whole1492 R a q o W B H V he
  have h₀ : T + cmds1492 R r 0 = base := by
    dsimp only [cmds1492,r]
    rw [sum1492,← add_assoc]
    simp only [zero_mul,zero_div,max_self,add_zero]
    rfl
  have h₁ : T + cmds1492 R r κ = top := by
    dsimp only [cmds1492,r]
    rw [sum1492,← add_assoc]
  rw [←h₀] at hc ⊢
  rw [←h₁]
  exact ⟨onTable1492 R a z r 0 (f 0),onTable1492 R a z r κ (f κ),
    view1492 R a z r 0 (f 0) T hz,view1492 R a z r κ (f κ) T hz,
    support1492 R a z r (f 0) T F hc,
    bump1492 R a z r κ (f 0) (f κ) (fun _ => rfl),
    sumGroups1492 R a q o W B H V he 0 κ,sumBills1492 R a q o W B H V he 0 κ⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realize1492
