import SK253Choose
import SK253Phase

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


/-- The coupling selected before the auxiliary variable, the sensor
phases, the sample, and the energy budget. -/
theorem realize253 {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m)
    (hn : 0 < n) (hy : 1 ≤ y) :
    let h := q+t
    let δ := (m+n)/(2*y)
    let H := h + δ
    let R := H + m + n
    let A := R/(H+m)
    let B := R/(H+n)
    let d := H*R/((H+m)*(H+n))
    ∃ p : ℚ, 0 < p ∧ ∀ᶠ M : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-M) →
      ∀ u v a : ℂ, ‖u‖^2 = m*A/y^2 → ‖v‖^2 = n*B/y^2 →
      let c := (1-z)*(p:ℂ)*u*v
      ‖c‖ < 1 ∧ ∀ e : ℝ, e ≤ (m*A+n*B)*((‖a‖^2+1)/y^2) + h*d →
      ((e - 2*(star c * (u*a) * (v*star a)).re)/(1-‖c‖^2))/2 -
        (h+m+n)/2 + rawBetween (q,q+m) (-(t+n),-t)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((‖a‖^2+1)/y^2 - 1) := by
  intro h δ H R A B d
  let b := m*n/((H+m)*(H+n))
  have hy' := zero_lt_one.trans_le hy
  have hh : 0 < h := add_pos hq ht
  have hd : 0 < δ := div_pos (add_pos hm hn) (by positivity)
  have hH : 0 < H := add_pos hh hd
  have hR : 0 < R := add_pos (add_pos hH hm) hn
  obtain ⟨p,hp,hp'⟩ := choose253 hm hn hh hy
  refine ⟨p,hp,?_⟩
  filter_upwards [hp'] with M hM
  intro z hz u v a hu hv c
  let w := (1-z)*(p:ℂ)/((y^2/R : ℝ):ℂ)
  let l := (y:ℂ)*u
  let r := (y:ℂ)*v
  let c₀ := l*r/(R:ℂ)
  have hl : ‖l‖^2 = m*A := by
    rw [show l = (y:ℂ)*u from rfl,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_of_nonneg hy'.le,hu,mul_div_cancel₀ _ (pow_pos hy' 2).ne']
  have hr : ‖r‖^2 = n*B := by
    rw [show r = (y:ℂ)*v from rfl,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_of_nonneg hy'.le,hv,mul_div_cancel₀ _ (pow_pos hy' 2).ne']
  have h0 : ‖c₀‖^2 = b := crossSize241 hm hn hH l r hl hr
  have hadj : w*c₀ = c := adjust253 hR hy' u v _
  have hnorm : ‖c‖^2 = b*‖w‖^2 := by rw [← hadj,norm_mul,mul_pow,h0,mul_comm]
  have hphase : (star c * (u*a) * (v*star a)).re = R*b*(‖a‖^2/y^2)*w.re := by
    have hne := Complex.ofReal_ne_zero.mpr hy'.ne'
    have h1 : l*a/y = u*a := by unfold l;field_simp
    have h2 : r*star a/y = v*star a := by unfold r;field_simp
    rw [← hadj,← h1,← h2,← h0]
    exact cross253 hR l r a w
  obtain ⟨hs,hval⟩ := hM z hz
  refine ⟨(sq_lt_one_iff₀ (norm_nonneg _)).mp (hnorm.trans_lt hs),?_⟩
  intro e he
  rw [reflect241,hnorm,hphase]
  exact hval _ e (sq_nonneg _) he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realize253
