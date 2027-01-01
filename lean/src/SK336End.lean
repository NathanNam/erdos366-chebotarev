import SK335End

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


variable {α : Type} {l : Filter α} {n : α → ℕ}
  {f g a b D : α → ℂ} {c x u v : ℂ}

theorem decay336 (hn : Tendsto n l atTop) (hf : Tendsto f l (𝓝 c)) (hc : ‖c‖ < 1) :
    Tendsto (fun j => f j ^ n j) l (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hc
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    ((norm_nonneg _).trans hr.le) hr').comp hn
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hf.norm.eventually (gt_mem_nhds hr)] with j hj
  change ‖f j ^ n j‖ ≤ r ^ n j
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (show ‖f j‖ < r from hj)) _

theorem converge336 (hn : Tendsto n l atTop) (hf : Tendsto f l (𝓝 c))
    (hg : Tendsto g l (𝓝 x)) (hx : ‖c*x‖ < 1) :
    Tendsto (fun j => poly335 (n j) (f j) (g j)) l (𝓝 ((1:ℂ)/(1+c*x))) := by
  have h₁ : 1+c*x ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr hx).trans_le (lower335 c x le_rfl))
  have hp := decay336 hn (hf.mul hg).neg (by rw [norm_neg];exact hx)
  have hq := (tendsto_const_nhds (x:=(1:ℂ))).add (hf.mul hg)
  have ht := ((tendsto_const_nhds (x:=(1:ℂ))).sub hp).div hq h₁
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hq.eventually_ne h₁] with j hj
  exact (div_eq_iff hj).mpr ((denom335 (n j) (f j) (g j)).symm.trans (mul_comm ..))

theorem paired336 (hn : Tendsto n l atTop) (hf : Tendsto f l (𝓝 c))
    (hg : Tendsto g l (𝓝 x)) (hx : ‖c*x‖ < 1) (ha : Tendsto a l (𝓝 u))
    (hb : Tendsto b l (𝓝 v)) (hd : Tendsto D l (𝓝 0)) :
    Tendsto (fun j => adjust335 (n j) (D j) (f j) (g j) (a j) (b j)) l
      (𝓝 ((u+x*v)/(1+c*x))) ∧
    Tendsto (fun j => couple335 (n j) (f j) (g j) (b j)) l
      (𝓝 ((x+v)/(1+c*x))) := by
  have hi := converge336 hn hf hg hx
  have h₁ : 1+c*x ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr hx).trans_le (lower335 c x le_rfl))
  have he : u + (1-0)*x*(1/(1+c*x))*(v-c*u) = (u+x*v)/(1+c*x) := by
    simp only [div_eq_mul_inv]
    linear_combination -u * (mul_inv_cancel₀ h₁)
  constructor
  · rw [← he]
    exact ha.add (((((tendsto_const_nhds (x:=(1:ℂ))).sub hd).mul hg).mul hi).mul
      (hb.sub (hf.mul ha)))
  · rw [show (x+v)/(1+c*x) = 1/(1+c*x)*(x+v) by ring]
    exact hi.mul (hg.add hb)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.decay336
#print axioms Erdos366.Skeleton.Neutral.converge336
#print axioms Erdos366.Skeleton.Neutral.paired336
