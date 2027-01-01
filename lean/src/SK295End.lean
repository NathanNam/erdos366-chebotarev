import SK295Run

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

def scale295 (r : ℝ) (m : ℕ) := 1 + 2 * (r^m/(1-r))

theorem factors295 (r : ℝ) (hr : r < 1) (d : Link295) (hd : ‖d.c‖ ≤ r) (m : ℕ) :
    factor295 d m ≤ scale295 r m := by
  have hr₀ := (norm_nonneg d.c).trans hd
  unfold factor295 scale295 excess294
  gcongr

theorem major295 (ds : List Link295) {r : ℝ} (hr : r < 1)
    (hs : ∀ d ∈ ds, ‖d.c‖ ≤ r) (m : ℕ) :
    overhead295 m ds ≤ (scale295 r m)^ds.length := by
  induction ds with
  | nil => simp [overhead295]
  | cons d ds ih =>
    rw [List.length_cons,pow_succ',overhead295,List.map_cons,List.prod_cons]
    have hh := factors295 r hr d (hs d (by simp)) m
    exact mul_le_mul hh (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))
      (zero_le_one.trans (overhead_ge295 ds m))
      (zero_le_one.trans ((factor_ge295 d m).trans hh))

/-- One cycle length for all chains of bounded length and coupling.
The signal amplitudes, phases and initial state need no uniform bound. -/
theorem uniform295 (N : ℕ) {r ε : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (ω : ℂ) (hw : IsPrimitiveRoot ω size[n])
      (s : State294) (ds : List Link295), ds.length ≤ N → (∀ d ∈ ds, ‖d.c‖ ≤ r) →
      (𝔼 p, value294 (run295 hw s ds p)) ≤
        (1+ε) * (value294 s + charge295 ds) := by
  have ht : Tendsto (fun n => (scale295 r n)^N) atTop (𝓝 1) := by
    unfold scale295
    simpa only [zero_div,mul_zero,add_zero,one_pow] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).div_const (1-r)).const_mul
        (2:ℝ)).const_add (1:ℝ)).pow N
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right (1:ℝ) he))] with n hn
  intro ω hw s ds hlen hd
  have h₁ : 1 ≤ scale295 r n :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg (pow_nonneg hr₀ _) (sub_nonneg.mpr hr.le)))
  have h₂ := (major295 ds hr hd n).trans (pow_le_pow_right₀ h₁ hlen)
  refine (list295 hw s ds).trans (mul_le_mul_of_nonneg_right (h₂.trans hn.le) (add_nonneg ?_ ?_))
  · exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (input294 _ _ _ s.inside)
  · exact List.sum_nonneg fun v hv => by
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
      exact toll_nonneg295 _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale295
#print axioms Erdos366.Skeleton.Neutral.factors295
#print axioms Erdos366.Skeleton.Neutral.major295
#print axioms Erdos366.Skeleton.Neutral.uniform295
