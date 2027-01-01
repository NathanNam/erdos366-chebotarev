import SK253Bill
import SK253Slope
import SK253Tube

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


/-- A single rational coefficient pays for all sample sizes, all phases,
and every sufficiently small auxiliary disk at the same time. -/
theorem choose253 {m n h y : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hy : 1 ≤ y) :
    let δ := (m+n)/(2*y)
    let H := h + δ
    let R := H + m + n
    let A := R/(H+m)
    let B := R/(H+n)
    let d := H*R/((H+m)*(H+n))
    let b := m*n/((H+m)*(H+n))
    ∃ p : ℚ, 0 < p ∧ ∀ᶠ M : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-M) →
      let w := (1-z)*(p:ℂ)/((y^2/R : ℝ):ℂ)
      b*‖w‖^2 < 1 ∧
      ∀ s e : ℝ, 0 ≤ s → e ≤ (m*A+n*B)*((s+1)/y^2) + h*d →
      ((e - 2*(R*b*(s/y^2)*w.re))/(1-b*‖w‖^2))/2 -
        (h+m+n)/2 + rawBetween (h,h+m) (-n,0)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((s+1)/y^2 - 1) := by
  intro δ H R A B d b
  have hy' := zero_lt_one.trans_le hy
  have hδ : 0 < δ := div_pos (add_pos hm hn) (by positivity)
  have hH : 0 < H := add_pos hh hδ
  have hr : m+n < R := by unfold R; linarith
  have hR := (add_pos hm hn).trans hr
  obtain ⟨p,hp,ht⟩ := tube253 (div_pos (pow_pos hy' 2) hR) (add_pos hm hn)
    hr (intercept253 hm hn hh hy)
  refine ⟨p,hp,?_⟩
  filter_upwards [ht] with M hM
  intro z hz w
  obtain ⟨⟨hw,hi⟩,hg⟩ := hM z hz
  refine ⟨hw,?_⟩
  intro s e hs he
  have he' := slope253 (e := e) (y := y) hm hn hh hδ hs w he hw hg
  change ((m*A+n*B)*(1/y^2)+h*d)/(1-b*‖w‖^2)/2 -
        (h+m+n)/2 + rawBetween (h,h+m) (-n,0)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((0+1)/y^2 - 1) at hi
  change (e - 2*(R*b*(s/y^2)*w.re))/(1-b*‖w‖^2) ≤
      ((m*A+n*B)*(1/y^2)+h*d)/(1-b*‖w‖^2)+(m+n)*(s/y^2) at he'
  linear_combination hi + he'/2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.choose253
