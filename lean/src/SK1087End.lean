import SK1086End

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


open Real Finset
attribute [local instance] Cone.costs
set_option maxHeartbeats 950000
variable {X : Type} [Finite X] {L : PriceModel}
    {b d : ℝ} {z : X → L.K}

omit [Finite X] in
theorem tail1087 (hb : 0 < b) (hd : 0 < d)
    (hz : ∀ x, L.av (z x) ≤ exp (-(d/b))) (x : X) :
    L.av ((z^(last999 b+1)) x) ≤ exp (-(b*d)) := by
  have h : b^2 ≤ ((last999 b+1:ℕ):ℝ) :=
    not_lt.mp (fun h => (Nat.lt_irrefl _) ((range999 hb _).mpr h))
  rw [Pi.pow_apply,map_pow]
  refine (pow_le_pow_left₀ (L.av.nonneg _) (hz x) _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff]
  calc
    b*d = b^2 * (d/b) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem wire1087 (hb : 0 < b) (hd : 0 < d)
    (hz : ∀ x, L.av (z x) ≤ exp (-(d/b)))
    {f : ℕ → ℝ} (h : f 0 = 0) (hm : Monotone f)
    (c : Body L X) (a p : Plane) (ht : c + Body.tap L a z = c) :
    (c + (Leg.series L z f).atSite p).FrameLE
      (c + (cut1086 L z (last999 b) f).atSite p) (boseCost (dist a p) (b*d)) := by
  have hi x := (hz x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos hd hb).le))
  have h₁ := (sandwich1086 L z (last999 b) f hi h hm).2
  have h₂ := Body.wire_power (v:=z) (fun x y e => by simp only [Pi.pow_apply,e])
    (mul_pos hb hd) (tail1087 hb hd hz) a p
  have hw := h₂.add_left c
  rw [← add_assoc,ht] at hw
  refine (hw.add_right _).sandwich ?_ le_rfl
  rw [add_right_comm,add_assoc,← Leg.atSite_add]
  exact add_le_add le_rfl (Leg.atSite_mono h₁ p)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tail1087
#print axioms Erdos366.Skeleton.Neutral.wire1087
