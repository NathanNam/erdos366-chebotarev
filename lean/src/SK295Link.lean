import SK294End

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


open Finset
open scoped BigOperators
local notation "size[" n "]" => 2*((n:ℕ)+1)
set_option maxHeartbeats 8200000
variable {m : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω size[m])

structure Link295 where
  c : ℂ
  h : ℂ
  k : ℂ
  a : ℂ
  b : ℂ
  hc : ‖c‖ < 1
  ha : ‖a‖ = 1
  hb : ‖b‖ = 1

def toll295 (d : Link295) : ℝ := local294 d.c d.h d.k

def factor295 (d : Link295) (m : ℕ) : ℝ := 1 + 2*excess294 d.c m

theorem factor_ge295 (d : Link295) (m : ℕ) : 1 ≤ factor295 d m := by
  have he : 0 ≤ excess294 d.c m := div_nonneg (by positivity) (sub_nonneg.mpr d.hc.le)
  exact le_add_of_nonneg_right (by positivity)

theorem factor_limit295 (d : Link295) : Tendsto (factor295 d) atTop (𝓝 1) := by
  unfold factor295
  simpa only [mul_zero,add_zero] using
    (((zero294 d.c d.hc).const_mul (2:ℝ)).const_add (1:ℝ))

theorem toll_nonneg295 (d : Link295) : 0 ≤ toll295 d :=
  (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (output294 _ d.h d.k d.hc)

def act295 (d : Link295) (s : State294) (j : Fin size[m]) : State294 :=
  let w := spin294 s d.a d.b d.ha d.hb
  step294 (spin294 w (ω^j.val) (ω^j.val) (unit294 hw j) (unit294 hw j)) d.c d.h d.k d.hc

theorem one295 (d : Link295) (s : State294) :
    (𝔼 j, value294 (act295 hw d s j)) ≤
      factor295 d m * (value294 s + toll295 d) := by
  have hr : value294 (spin294 s d.a d.b d.ha d.hb) = value294 s :=
    (rotate294 s.x s.u s.v d.a d.b s.inside d.ha d.hb).2
  have hh := budget294 hw (spin294 s d.a d.b d.ha d.hb) d.c d.h d.k d.hc
  rw [hr] at hh
  exact hh


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Link295
#print axioms Erdos366.Skeleton.Neutral.toll295
#print axioms Erdos366.Skeleton.Neutral.factor295
#print axioms Erdos366.Skeleton.Neutral.factor_ge295
#print axioms Erdos366.Skeleton.Neutral.factor_limit295
#print axioms Erdos366.Skeleton.Neutral.toll_nonneg295
#print axioms Erdos366.Skeleton.Neutral.act295
#print axioms Erdos366.Skeleton.Neutral.one295
