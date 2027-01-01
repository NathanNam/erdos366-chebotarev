import SK147Portal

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



/-- All variables are real. A, B and d are squared radii. b is the
squared magnitude of the off-diagonal entry. -/
theorem balance241 {m n h δ : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hδ : 0 < δ) :
    let z := h + δ
    let R := z + m + n
    let A := R/(z+m)
    let B := R/(z+n)
    let d := z*R/((z+m)*(z+n))
    let b := m*n/((z+m)*(z+n))
    0 < d ∧ 0 < b ∧ 1-b = d ∧
    m*A + n*B = (m+n)*d + 2*R*b ∧ R*b = d * (m*n/z) := by
  intro z R A B d b
  have hz : 0 < z := add_pos hh hδ
  have hR : 0 < R := add_pos (add_pos hz hm) hn
  have h₁ := add_pos hz hm
  have h₂ := add_pos hz hn
  refine ⟨div_pos (mul_pos hz hR) (mul_pos h₁ h₂),div_pos (mul_pos hm hn) (mul_pos h₁ h₂),?_,?_,?_⟩
  · unfold b d R
    field_simp
    ring
  · unfold A B d b R
    field_simp
    ring
  · unfold b d
    field_simp

/-- Account for missing signal variance in both the diagonal and the
correlated part. This works below saturation too. -/
theorem variance241 {m n h δ y s e : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hδ : 0 < δ) (hy : 1 ≤ y) (hs : s + 1 ≤ y^2) :
    let z := h + δ
    let R := z + m + n
    let A := R/(z+m)
    let B := R/(z+n)
    let d := z*R/((z+m)*(z+n))
    let b := m*n/((z+m)*(z+n))
    e ≤ (m*A+n*B)*((s+1)/y^2) + h*d →
    (e - 2*(R*b*(s/y^2)))/(1-b) ≤ h+m+n + 2*(m*n/z)/y^2 := by
  intro z R A B d b he
  obtain ⟨hd,_,hd',hc,hb⟩ := balance241 hm hn hh hδ
  have hp : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have ht : (s+1)/y^2 ≤ 1 := (div_le_one (by positivity : 0 < y^2)).mpr hs
  change 1-b = d at hd'
  change m*A+n*B=(m+n)*d+2*R*b at hc
  change R*b=d*(m*n/z) at hb
  change 0 < d at hd
  rw [hd',div_le_iff₀ hd]
  rw [hc,mul_assoc (2:ℝ) R b,hb] at he
  rw [hb]

  have hx := mul_le_mul_of_nonneg_left ht (mul_pos (add_pos hm hn) hd).le
  linear_combination he + hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.balance241
#print axioms Erdos366.Skeleton.Neutral.variance241
