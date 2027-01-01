import SK509End
import SK284Partner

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


open WindowPrice Finset
variable {κ μ : ℝ} (hk : 0 < κ) (hμ : 0 < μ)
include hk hμ

theorem units514 (b : Prop) (I J : Band) (hr : Sensor.ratio J = Sensor.ratio I)
    {q t m n : ℝ} (hz : (κ/I.hi,κ/I.lo) = (q,q+m)) (hw : (κ/J.hi,κ/J.lo) = (t,t+n))
    (y : ℝ) :
    κ * goal509 b (μ / I.lo) (μ / J.lo) (Sensor.ratio I) y = μ * target286 b q t m n y := by
  let u := μ/κ
  have hpos : 0 < u := div_pos hμ hk
  have step (B : Band) (a c : ℝ) (h : (κ/B.hi,κ/B.lo) = (a,a+c)) :
      0 < a ∧ 0 < c ∧ μ/B.lo * Sensor.ratio B = u*a ∧ μ/B.lo - u*a = u*c := by
    obtain ⟨ha,hc⟩ := Prod.mk.inj h
    have hw' := div_lt_div_of_pos_left hk B.pos B.lt
    rw [ha,hc] at hw'
    have hlo := B.pos
    have hhi := B.hi_pos
    have h₀ : 0 < a := ha ▸ div_pos hk hhi
    have he : μ/B.lo = u*(a+c) := by rw [← hc]; unfold u; field_simp
    refine ⟨h₀,by linarith,?_,?_⟩
    · rw [← ha,Sensor.ratio]
      unfold u
      field_simp
    · rw [he]; ring
  obtain ⟨hq,hm,hq',hm'⟩ := step I q m hz
  obtain ⟨ht,hn,ht',hn'⟩ := step J t n hw
  rw [hr] at ht'
  have h := hom286 b hpos hq ht hm hn y
  have he : terminal259 (u*q) (u*t) = u*terminal259 q t := by unfold terminal259; ring
  rw [he,mul_add u (target286 ..)] at h
  rw [goal509,hq',ht',hm',hn',add_right_cancel h,← mul_assoc]
  rw [show κ*u = μ by unfold u; field_simp]

omit hk hμ in
theorem label514 (g w : Gal(E/ℚ)) (φ : E →+* ℂ) :
    (g = partner (InfinitePlace.mk φ).embedding w) = (g = partner φ w) := by
  apply labels284
  intro x
  change (InfinitePlace.mk (InfinitePlace.mk φ).embedding) x = (InfinitePlace.mk φ) x
  rw [InfinitePlace.mk_embedding]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.units514
#print axioms Erdos366.Skeleton.Neutral.label514
