import SK1527End
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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


open Real Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate (radius)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {η a b D : ℝ}

theorem arc1754 (ha : -D ≤ a) (hb : b ≤ D) (hab : a < b) (hs : D ≤ 1) :
    (1-D)*(b-a) ≤ arctan b - arctan a := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope arctan (fun x => 1/(1+x^2))
    hab continuous_arctan.continuousOn (fun x _ => hasDerivAt_arctan x)
  apply (le_div_iff₀ (sub_pos.mpr hab)).mp
  rw [← e]
  have hx₁ := ha.trans hx.1.le
  have hx₂ := hx.2.le.trans hb
  have h₁ : x^2 ≤ D^2 := by nlinarith
  have h₂ : x^2 ≤ D := by nlinarith
  apply (le_div_iff₀ (by positivity : 0 < 1+x^2)).mpr
  nlinarith [mul_nonneg (by linarith : 0 ≤ D) (sq_nonneg x)]

theorem sine1754 (ha : -D ≤ a) (hb : b ≤ D) (hab : a < b) :
    (1-D)*(b-a) ≤ sin b - sin a := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope sin cos hab continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  apply (le_div_iff₀ (sub_pos.mpr hab)).mp
  rw [← e]
  have k := abs_cos_sub_cos_le x 0
  rw [cos_zero,sub_zero] at k
  have hx₀ : |x| ≤ D := abs_le.mpr ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩
  linarith only [(abs_le.mp (k.trans hx₀)).1]

theorem area1754 (I J : Sector) (hc : Centered a I) (hp : 0 < a) (hs : D ≤ 1)
    (hl : -D ≤ arctan J.lo) (hh : arctan J.hi ≤ D)
    (h : (1-D)*(2*a) ≤ arctan J.hi - arctan J.lo) :
    (1-D)^2 * I.mass ≤ J.mass := by
  have hr : I.mass ≤ a := by
    rw [centered_mass hc]
    exact (sin_le (arctan_nonneg.mpr hp.le)).trans (arctan_le_self hp.le)
  have m := mul_le_mul_of_nonneg_left hr (sq_nonneg (1-D))
  have j := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs)
  have k := sine1754 hl hh (arctan_strictMono J.lt)
  refine m.trans ?_
  rw [Sector.mass_eq,← sin_arctan,← sin_arctan]
  linarith only [j,k]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arc1754
#print axioms Erdos366.Skeleton.Neutral.sine1754
#print axioms Erdos366.Skeleton.Neutral.area1754
