import SK1060End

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


open Matrix Real Finset Sensor Asymptotic
attribute [local instance] Cone.costs
variable {X : Type} (P : PriceModel)
set_option maxHeartbeats 890000

theorem sumDegree1061 (f : X → P.K) (a b : ℕ) :
    finite991 P f a + finite991 P f b ≤ finite991 P f (a+b) := by
  refine ((generated991 P f a).add (generated991 P f b)).le ?_
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  change f ^ i * f ^ j ∈ _
  rw [← pow_add]
  exact (generated991 P f (a+b)).mem ⟨i+j,by omega⟩

theorem multiple1061 (f : X → P.K) (a b : ℕ) :
    b • finite991 P f a ≤ finite991 P f (b*a) := by
  induction b with
  | zero => rw [zero_smul]; exact Leg.nonneg _
  | succ n ih =>
    rw [succ_nsmul,Nat.succ_mul]
    exact le_trans (add_le_add ih le_rfl) (sumDegree1061 P f _ _)

theorem powers1061 (g : X → P.K) (m : Leg P X) (hg : g ∈ m.space) (n : ℕ) :
    finite991 P g n ≤ n • m := by
  have hp (k : ℕ) : g ^ k ∈ (k • m).space := by
    induction k with
    | zero => rw [pow_zero]; exact Leg.one _
    | succ k ih =>
      rw [pow_succ,succ_nsmul,Leg.space_add]
      exact Submodule.mul_mem_mul ih hg
  refine (generated991 P g n).le fun k => ?_
  have h : k.val • m ≤ n • m := nsmul_le_nsmul_left (Leg.nonneg m) (Nat.lt_succ_iff.mp k.isLt)
  exact (Leg.le_iff.mp h) (hp k.val)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sumDegree1061
#print axioms Erdos366.Skeleton.Neutral.multiple1061
#print axioms Erdos366.Skeleton.Neutral.powers1061
