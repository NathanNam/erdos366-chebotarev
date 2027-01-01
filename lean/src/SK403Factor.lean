import SK392End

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


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {ν F B : Type} [Field F] [Field B] [Finite ν]
    (U : Finset ν) (w : ν → ℝ)

def factor403 (m : ℕ) (d : ℤ) (z : ν → B) := (d:B) * (∏ i ∈ U, z i)^m

theorem size403 (a : Arena F B) (p : PriceAt B) (h : a.Generic p)
    (hw : ∀ i ∈ U, w i = 0) (m : ℕ) (d : ℤ) :
    p.av (factor403 U m d (a.x w)) = p.av (d:B) := by
  have he : (∏ i ∈ U, p.av (a.x w i)) = 1 :=
    Finset.prod_eq_one fun i hi => by rw [h.av_x,hw i hi,neg_zero,Real.exp_zero]
  rw [factor403,map_mul,map_pow,map_prod,he,one_pow,mul_one]

theorem sampled403 (a : Arena F B) (p : PriceAt B) (h : a.Generic p)
    (hw : ∀ i ∈ U, w i = 0) (m : ℕ) (d : ℤ) :
    p.av (factor403 U m d (a.x w)) ≤ 1 := by
  rw [size403 U w a p h hw]
  exact abv_le_one_of_isIntegral p.ultra (isIntegral_intCast _)

theorem exact403 {K : Type} [Field K] [NumberField K] [CharZero F] {ι : K →+* F}
    (S : Gauss.System ι) (hw : ∀ i ∈ U, w i = 0) (m : ℕ) (d : ℤ) (hd : d ≠ 0) :
    S.cold.av (factor403 U m d (S.arena.x w)) = 1 := by
  rw [size403 U w S.arena S.cold S.generic_cold hw,← map_intCast S.arena.emb d,S.cold_emb]
  exact trivAV_eq_one (by exact_mod_cast hd : (d:F) ≠ 0)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor403
#print axioms Erdos366.Skeleton.Neutral.size403
#print axioms Erdos366.Skeleton.Neutral.sampled403
#print axioms Erdos366.Skeleton.Neutral.exact403
