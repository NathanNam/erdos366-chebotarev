import SK1460End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

def cell1461 (w a b : ℝ) := change778 (weighted786 0) w a b

theorem grad1461 (t x : ℝ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (fun y => weighted786 0 (y+t)) (log (x+t)+1) x := by
  have h := (hasDerivAt_id' x).add_const t
  have hp := add_pos_of_pos_of_nonneg hx ht
  simp only [weighted786,add_zero]
  convert! h.mul (h.log hp.ne') using 1
  field_simp

theorem mono1461 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AntitoneOn (fun w => cell1461 w a b) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (f':=fun x =>
    (log x+1) - (log (x+a)+1) - (log (x+b)+1) + (log (x+a+b)+1)) ?_ ?_ ?_
  · unfold cell1461 change778 weighted786
    simp only [add_zero]
    exact (show Continuous (fun x => x * log x - (x+a) * log (x+a) - (x+b) * log (x+b) +
        (x+a+b)*log (x+a+b)) by fun_prop).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    have hp : 0 < x := hx
    have h₀ := grad1461 0 x le_rfl hp
    simp only [add_zero] at h₀
    have h₁ := grad1461 (a+b) x (add_nonneg ha hb) hp
    simp only [← add_assoc] at h₁
    exact (((h₀.sub (grad1461 a x ha hp)).sub (grad1461 b x hb hp)).add h₁).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hp : 0 < x := hx
    have hp₁ := add_pos_of_pos_of_nonneg hp ha
    have hp₂ := add_pos_of_pos_of_nonneg hp hb
    have hp₃ := add_pos_of_pos_of_nonneg hp₁ hb
    have h := log_le_log (mul_pos hp hp₃)
      (show x*(x+a+b) ≤ (x+a)*(x+b) by nlinarith only [mul_nonneg ha hb])
    rw [log_mul hp.ne' hp₃.ne',log_mul hp₁.ne' hp₂.ne'] at h
    linarith only [h]

theorem contact1461 (a b : ℝ) : cell1461 0 a b =
    (a+b)*log (a+b) - a*log a - b*log b := by
  simp only [cell1461,change778,weighted786,zero_add,add_zero]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cell1461
#print axioms Erdos366.Skeleton.Neutral.grad1461
#print axioms Erdos366.Skeleton.Neutral.mono1461
#print axioms Erdos366.Skeleton.Neutral.contact1461
