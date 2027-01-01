import SK482End
import SK244Excess
import SK241End
import SK387Node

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


open scoped ComplexConjugate
set_option maxHeartbeats 2300000

theorem product483 (x : ℂ) (a c t : ℝ) :
    entry464 x (conj x) a c t =
      ((a^2+c^2)*(‖x‖^2+1)-2*(t*a*c*‖x‖^2))/2 := by
  have h : (((t:ℂ)*a*c)*x*conj x).re = t*a*c*‖x‖^2 := by
    rw [mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [entry464,h,Complex.norm_conj,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

def slot483 (m n z y : ℝ) (x : ℂ) :=
  entry464 x (conj x)
    (amp482 (m*upper481 m n z) (height481 m n z) y)
    (amp482 (n*lower481 m n z) (height481 m n z) y)
    (Real.sqrt (coupling481 m n z))

theorem match483 {m n z y : ℝ} (hm : 0 < m) (hn : 0 < n) (hz : 0 < z) (hy : 0 < y)
    (h : ℝ) (x : ℂ) :
    let d := height481 m n z
    let b := coupling481 m n z
    let A := upper481 m n z
    let B := lower481 m n z
    2*slot483 m n z y x + h =
      ((m*A+n*B)*((‖x‖^2+1)/y^2) + h*d - 2*((z+m+n)*b*(‖x‖^2/y^2)))/(1-b) := by
  intro d b A B
  have hd : 0 < d := by unfold d height481; positivity
  have hb : 1-b = d := by
    unfold b coupling481 d height481
    field_simp
    ring
  obtain ⟨ha,hc,he⟩ := weights482 hm hn hz hy
  rw [hb,slot483,product483,ha,hc,he]
  unfold d b A B at *
  field_simp
  ring

theorem price483 {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m)
    (hn : 0 < n) (hy : 1 ≤ y) (x : ℂ) :
    let z := q+t+(m+n)/(2*y)
    slot483 m n z y x <
      (m+n)/2 * ((‖x‖^2+1)/y^2) +
      (m*Real.log (upper481 m n z) + n*Real.log (lower481 m n z) +
        (q+t)*Real.log (height481 m n z))/2 + extra387 (q+m) (t+n) q t y := by
  intro z
  have h : 0 < q+t := add_pos hq ht
  have hy' := zero_lt_one.trans_le hy
  have hz : 0 < z := by unfold z; positivity
  have he := match483 hm hn hz hy' (q+t) x
  have hbill := bill244 (s:=‖x‖^2) (Q:=2*slot483 m n z y x + (q+t)) hm hn h hy he.le
  rw [extra387,add_sub_cancel_left,add_sub_cancel_left,reflect241]
  unfold upper481 lower481 height481
  unfold z at *
  linarith only [hbill]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.product483
#print axioms Erdos366.Skeleton.Neutral.slot483
#print axioms Erdos366.Skeleton.Neutral.match483
#print axioms Erdos366.Skeleton.Neutral.price483
