import SK244End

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


/-- The strict comparison of the two slopes absorbs the sample-dependent
term. Only the constant part of the numerator retains the full denominator. -/
theorem slope253 {m n h δ y s e : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hδ : 0 < δ) (hs : 0 ≤ s) (w : ℂ) :
    let z := h + δ
    let R := z + m + n
    let A := R/(z+m)
    let B := R/(z+n)
    let d := z*R/((z+m)*(z+n))
    let b := m*n/((z+m)*(z+n))
    e ≤ (m*A+n*B)*((s+1)/y^2) + h*d →
    b*‖w‖^2 < 1 →
    (m+n)*(‖w‖^2-1) < 2*R*(w.re-1) →
    (e - 2*(R*b*(s/y^2)*w.re))/(1-b*‖w‖^2) ≤
      ((m*A+n*B)*(1/y^2)+h*d)/(1-b*‖w‖^2)+(m+n)*(s/y^2) := by
  intro z R A B d b he hw hsl
  obtain ⟨_,hb,hd,hc,_⟩ := balance241 hm hn hh hδ
  change 0 < b at hb
  change 1-b = d at hd
  change m*A+n*B = (m+n)*d + 2*R*b at hc
  have hp := mul_le_mul_of_nonneg_left hsl.le
    (mul_nonneg hb.le (div_nonneg hs (sq_nonneg y)))
  have hden := sub_pos.mpr hw
  rw [div_le_iff₀ hden, add_mul _ _ (1-b*‖w‖^2), div_mul_cancel₀ _ hden.ne']
  rw [hc, ← hd] at he ⊢
  linear_combination he + hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slope253
