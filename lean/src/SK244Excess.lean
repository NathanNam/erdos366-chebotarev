import SK241Bill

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


/-- Keep the exact excess over the pooled normalization at each sample. -/
theorem variance244 {m n h δ y s e : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hδ : 0 < δ) :
    let z := h + δ
    let R := z + m + n
    let A := R/(z+m)
    let B := R/(z+n)
    let d := z*R/((z+m)*(z+n))
    let b := m*n/((z+m)*(z+n))
    e ≤ (m*A+n*B)*((s+1)/y^2) + h*d →
    (e - 2*(R*b*(s/y^2)))/(1-b) ≤ h+(m+n)*((s+1)/y^2) + 2*(m*n/z)/y^2 := by
  intro z R A B d b he
  obtain ⟨hd,_,hd',hc,hb⟩ := balance241 hm hn hh hδ
  change 1-b = d at hd'
  change m*A+n*B=(m+n)*d+2*R*b at hc
  change R*b=d*(m*n/z) at hb
  change 0 < d at hd
  rw [hd',div_le_iff₀ hd]
  rw [hc,mul_assoc (2:ℝ) R b,hb] at he
  rw [hb]

  linear_combination he

theorem bill244 {m n h y s Q : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hy : 1 ≤ y) :
    let δ := (m+n)/(2*y)
    let z := h + δ
    let R := z + m + n
    let A := R/(z+m)
    let B := R/(z+n)
    let d := z*R/((z+m)*(z+n))
    let b := m*n/((z+m)*(z+n))
    Q ≤ ((m*A+n*B)*((s+1)/y^2) + h*d - 2*(R*b*(s/y^2)))/(1-b) →
    Q/2 - (h+m+n)/2 + rawBetween (h,h+m) (-n,0)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((s+1)/y^2 - 1) := by
  intro δ z R A B d b hQ
  have hp := zero_lt_one.trans_le hy
  have hd : 0 < δ := div_pos (add_pos hm hn) (by positivity)
  have h₁ := variance244 (e := (m*A+n*B)*((s+1)/y^2) + h*d) hm hn hh hd le_rfl
  have h₂ := gain241 hm hn hh hd
  have h₃ := room241 hm hn hh hy
  have hv : Q ≤ h+(m+n)*((s+1)/y^2) + 2*(m*n/z)/y^2 := hQ.trans h₁
  have hg : rawBetween (h,h+m) (-n,0) / 2 ≤
      (m * Real.log A + n * Real.log B + h * Real.log d) / 2 + δ / 2 := h₂
  have hr : m*n/z/y^2 + δ/2 < (m+n)/2 * Real.log (1+jointConstant/y) := h₃
  linear_combination hv / 2 + hg + hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.variance244
#print axioms Erdos366.Skeleton.Neutral.bill244
