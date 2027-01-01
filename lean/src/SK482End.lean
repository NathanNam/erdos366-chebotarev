import SK481End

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


set_option maxHeartbeats 1100000

def amp482 (a d y : ℝ) := (y / Real.sqrt a * Real.sqrt d)⁻¹

theorem square482 {a d y : ℝ} (ha : 0 < a) (hd : 0 < d) (hy : 0 < y) :
    amp482 a d y ^ 2 = a/(d*y^2) := by
  rw [amp482,inv_pow,mul_pow,div_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hd.le]
  field_simp

theorem mixed482 {a b c d y R : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hy : 0 < y) (hr : 0 < R) (he : a*b = R^2*c) :
    Real.sqrt c * amp482 a d y * amp482 b d y = R*c/(d*y^2) := by
  have hl : 0 < Real.sqrt c * amp482 a d y * amp482 b d y := by
    unfold amp482
    positivity
  have ht : 0 < R*c/(d*y^2) := by positivity
  apply (sq_eq_sq₀ hl.le ht.le).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hc.le,square482 ha hd hy,square482 hb hd hy]
  field_simp
  nlinarith [congrArg (fun x => c*x) he]

theorem weights482 {m n z y : ℝ} (hm : 0 < m) (hn : 0 < n) (hz : 0 < z) (hy : 0 < y) :
    let d := height481 m n z
    let b := coupling481 m n z
    let A := upper481 m n z
    let B := lower481 m n z
    let a := amp482 (m*A) d y
    let c := amp482 (n*B) d y
    a^2 = m*A/(d*y^2) ∧ c^2 = n*B/(d*y^2) ∧
      Real.sqrt b * a * c = (z+m+n)*b/(d*y^2) := by
  intro d b A B a c
  have ha : 0 < m*A := by unfold A upper481; positivity
  have hc : 0 < n*B := by unfold B lower481; positivity
  have hd : 0 < d := by unfold d height481; positivity
  have hb : 0 < b := by unfold b coupling481; positivity
  refine ⟨square482 ha hd hy,square482 hc hd hy,mixed482 ha hc hb hd hy (by positivity) ?_⟩
  unfold b coupling481 A upper481 B lower481
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.amp482
#print axioms Erdos366.Skeleton.Neutral.square482
#print axioms Erdos366.Skeleton.Neutral.mixed482
#print axioms Erdos366.Skeleton.Neutral.weights482
