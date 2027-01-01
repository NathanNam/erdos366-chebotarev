import SK261Tangent
import SK261Radii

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


omit [IsGalois ℚ E] in
theorem width261 (z : L × Gal(E/ℚ) × Band) {q m : ℝ}
    (hz : reciprocal d p z = (q,q+m)) : 0 < m := by
  let B := expanded d z.1 z.2.2 p.κ₀ p.pos G
  have h := div_lt_div_of_pos_left p.pos B.pos B.lt
  change (p.κ₀/B.hi,p.κ₀/B.lo) = (q,q+m) at hz
  rw [(Prod.mk.inj hz).1,(Prod.mk.inj hz).2] at h
  linarith

omit [IsGalois ℚ E] in
theorem average261 (g : Gal(E/ℚ)) {q t m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (𝔼 k, target259 q t m n (rad261 d p a i l g k) + terminal259 q t) ≤
      target259 q t m n (Real.sqrt (1+(rmsCap d p a i l)^2)) + terminal259 q t := by
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp
    (Nat.cast_pos.mp (batch_pos G))
  have h := logMean261 _ (bottom261 d p a i l g) (floor244 d p a i l) (batch261 d p a i l g)
  simp only [target259,expect_add_distrib,Fintype.expect_const,← mul_expect]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))) le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.width261
#print axioms Erdos366.Skeleton.Neutral.average261
