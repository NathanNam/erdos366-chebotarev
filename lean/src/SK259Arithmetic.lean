import SK259Cancel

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


open PowerPrice
/-- Terminal contribution for a pair of one-page sensors. -/
def terminal259 (q t : ℝ) : ℝ := (q+t)*(1-Real.eulerMascheroniConstant)/2

/-- The width and interaction terms appearing in charge244, before
the external mass and batch factors. -/
def target259 (q t m n y : ℝ) : ℝ :=
  (rawOne (q,q+m)+rawOne (t,t+n))/2 - rawBetween (q,q+m) (-(t+n),-t)/2 +
    (m+n)/2 * Real.log (y^2+jointConstant*y)

def change259 (q m A d y α : ℝ) : ℝ :=
  m*(Real.log ((m*A/y^2)/((q+m)*Real.exp (-2*α)))/2) +
  q*(Real.log ((q*d)/((q+m)*Real.exp (-2*α)))/2)

theorem arithmetic259 {q t m n A B d y : ℝ} (hq : 0<q) (ht : 0<t) (hm : 0<m) (hn : 0<n)
    (hA : 0<A) (hB : 0<B) (hd : 0<d) (hy : 0<y) (α : ℝ) :
    (m+n)/2 * Real.log (1+jointConstant/y) +
      (q+t+m+n)/2 - rawBetween (q,q+m) (-(t+n),-t)/2 +
      (m * Real.log A + n * Real.log B + (q+t) * Real.log d)/2 -
      (change259 q m A d y α + change259 t n B d y α) +
      ((q+m)*lossRate α + (t+n)*lossRate α) =
    target259 q t m n y + terminal259 q t + (q+t+m+n)*Real.exp (-2*α)/2 := by
  have hc : 0 < jointConstant := lt_trans (by norm_num) constantLower241
  have hlog : Real.log (y^2+jointConstant*y) = 2*Real.log y + Real.log (1+jointConstant/y) := by
    rw [show y^2+jointConstant*y = y^2*(1+jointConstant/y) by field_simp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  unfold target259 terminal259 change259
  rw [hlog]
  linear_combination cancel259 hq hm hA hd hy α + cancel259 ht hn hB hd hy α

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.terminal259
#print axioms Erdos366.Skeleton.Neutral.target259
#print axioms Erdos366.Skeleton.Neutral.change259
#print axioms Erdos366.Skeleton.Neutral.arithmetic259
