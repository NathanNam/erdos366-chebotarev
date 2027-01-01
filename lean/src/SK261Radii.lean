import SK260End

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


open Finset PowerPrice
open scoped BigOperators
attribute [local instance] Cone.costs
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
local notation "ι₀" => algebraMap E (AlgebraicClosure E)
variable (D : PairData181)
local notation "U₀" => system196 D ι₀ (embedding196 E)
set_option maxHeartbeats 9000000

def rad261 (g : Gal(E/ℚ)) (k : Fin (batch G)) :=
  Real.sqrt ((𝔼 φ : E →+* ℂ, 𝔼 r, ‖φ (g (sample244 d p a i l k r))‖^2) + 1)

omit [IsGalois ℚ E] in
theorem bottom261 (g : Gal(E/ℚ)) (k : Fin (batch G)) :
    1 ≤ rad261 d p a i l g k := by
  unfold rad261
  apply Real.one_le_sqrt.mpr
  apply le_add_of_nonneg_left
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

omit [IsGalois ℚ E] in
theorem exact261 (g : Gal(E/ℚ)) (k : Fin (batch G)) :
    (rad261 d p a i l g k)^2 =
      (𝔼 φ : E →+* ℂ, 𝔼 r, ‖φ (g (sample244 d p a i l k r))‖^2) + 1 := by
  unfold rad261
  refine Real.sq_sqrt (add_nonneg ?_ zero_le_one)
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

omit [IsGalois ℚ E] in
theorem batch261 (g : Gal(E/ℚ)) :
    (𝔼 k, (rad261 d p a i l g k)^2) ≤ Real.sqrt (1+(rmsCap d p a i l)^2)^2 := by
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp
    (Nat.cast_pos.mp (batch_pos G))
  simp_rw [exact261]
  rw [expect_add_distrib,Fintype.expect_const,expect_comm,Real.sq_sqrt (by positivity),add_comm]
  exact add_le_add le_rfl (rms244 d p a i l g)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rad261
#print axioms Erdos366.Skeleton.Neutral.bottom261
#print axioms Erdos366.Skeleton.Neutral.exact261
#print axioms Erdos366.Skeleton.Neutral.batch261
