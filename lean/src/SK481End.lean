import SK480Real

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


set_option maxHeartbeats 1200000

def pulse481 (b d : ℝ) : ℝ := Real.sqrt b / (1+Real.sqrt d)

theorem circle481 {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (he : 1-b = d) :
    |pulse481 b d| < 1 ∧ high480 (pulse481 b d) = Real.sqrt d ∧
      mix480 (pulse481 b d) = Real.sqrt b := by
  have hl := Real.sqrt_pos.mpr hb
  have hr := Real.sqrt_pos.mpr hd
  have h : (Real.sqrt b)^2+(Real.sqrt d)^2 = 1 := by
    rw [Real.sq_sqrt hb.le,Real.sq_sqrt hd.le]
    linarith
  have hd' : 0 < 1+Real.sqrt d := by positivity
  have hq : 1+(pulse481 b d)^2 = 2/(1+Real.sqrt d) := by
    unfold pulse481
    field_simp
    nlinarith
  refine ⟨?_,?_,?_⟩
  · unfold pulse481
    rw [abs_of_pos (div_pos hl hd'),div_lt_iff₀ hd']
    nlinarith
  · rw [high480,hq,div_eq_iff (by positivity : 2/(1+Real.sqrt d) ≠ 0)]
    rw [show 1-(pulse481 b d)^2 = 2-(1+(pulse481 b d)^2) by ring,hq]
    field_simp
    ring
  · rw [mix480,hq]
    unfold pulse481
    field_simp

def upper481 (m n z : ℝ) := (z+m+n)/(z+m)
def lower481 (m n z : ℝ) := (z+m+n)/(z+n)
def height481 (m n z : ℝ) := z*(z+m+n)/((z+m)*(z+n))
def coupling481 (m n z : ℝ) := m*n/((z+m)*(z+n))
def parameter481 (m n z : ℝ) := pulse481 (coupling481 m n z) (height481 m n z)

theorem realize481 {m n z : ℝ} (hm : 0 < m) (hn : 0 < n) (hz : 0 < z) :
    |parameter481 m n z| < 1 ∧
    high480 (parameter481 m n z) = Real.sqrt (height481 m n z) ∧
    mix480 (parameter481 m n z) = Real.sqrt (coupling481 m n z) := by
  have hd : 0 < height481 m n z := by unfold height481; positivity
  have hb : 0 < coupling481 m n z := by unfold coupling481; positivity
  refine circle481 hb hd ?_
  unfold height481 coupling481
  field_simp
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pulse481
#print axioms Erdos366.Skeleton.Neutral.circle481
#print axioms Erdos366.Skeleton.Neutral.upper481
#print axioms Erdos366.Skeleton.Neutral.lower481
#print axioms Erdos366.Skeleton.Neutral.height481
#print axioms Erdos366.Skeleton.Neutral.coupling481
#print axioms Erdos366.Skeleton.Neutral.parameter481
#print axioms Erdos366.Skeleton.Neutral.realize481
