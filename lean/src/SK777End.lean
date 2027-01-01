import SK740End
import SK160Continuous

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


open Real Set
set_option maxHeartbeats 2700000

def loss777 (t x : ℝ) := (t + x*log x - x*log (x+t))/t^2

def grad777 (t x : ℝ) := (log x + 1 - (log (x+t) + x/(x+t)))/t^2

variable {t x : ℝ}

theorem bounds777 (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ loss777 t x ∧ loss777 t x ≤ 1 / (x+t) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [loss777,zero_mul,zero_mul,add_zero,sub_zero,zero_add]
    exact ⟨by positivity,le_of_eq (by field_simp)⟩
  have hu := add_pos h ht
  have hl := log_le_sub_one_of_pos (div_pos hu h)
  have hr := log_le_sub_one_of_pos (div_pos h hu)
  rw [log_div hu.ne' h.ne'] at hl
  rw [log_div h.ne' hu.ne'] at hr
  have hl' := mul_le_mul_of_nonneg_left hl h.le
  have hr' := mul_le_mul_of_nonneg_left hr hu.le
  rw [mul_sub x ((x+t)/x),mul_div_cancel₀ _ h.ne'] at hl'
  rw [mul_sub (x+t) (x/(x+t)),mul_div_cancel₀ _ hu.ne'] at hr'
  unfold loss777
  refine ⟨div_nonneg (by linarith only [hl']) (sq_nonneg t),?_⟩
  rw [div_le_div_iff₀ (sq_pos_of_pos ht) hu]
  linarith only [mul_le_mul_of_nonneg_left hr' h.le]

theorem continuous777 (ht : 0 < t) : ContinuousOn (loss777 t) (Ici 0) := by
  unfold loss777
  have h : ContinuousOn (fun x : ℝ => log (x+t)) (Ici 0) :=
    (continuousOn_id.add continuousOn_const).log fun x hx =>
      (add_pos_of_nonneg_of_pos (mem_Ici.mp hx) ht).ne'
  exact (continuousOn_const.add (show Continuous (fun x : ℝ => x * log x) by
    fun_prop).continuousOn).sub (continuousOn_id.mul h) |>.div_const _

theorem first777 (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (loss777 t) (grad777 t x) x := by
  have h := hasDerivAt_id' x
  have h₁ := h.mul (h.log hx.ne')
  have h₂ := h.mul ((h.add_const t).log (add_pos hx ht).ne')
  convert! (((h₁.const_add t).sub h₂).div_const (t^2)) using 1
  unfold grad777
  field_simp

theorem second777 (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (grad777 t) (1/(x*(x+t)^2)) x := by
  have h := hasDerivAt_id' x
  have h₁ := (h.log hx.ne').add_const 1
  have h₂ := ((h.add_const t).log (add_pos hx ht).ne').add
    (h.div (h.add_const t) (add_pos hx ht).ne')
  convert! ((h₁.sub h₂).div_const (t^2)) using 1
  field_simp
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss777
#print axioms Erdos366.Skeleton.Neutral.grad777
#print axioms Erdos366.Skeleton.Neutral.bounds777
#print axioms Erdos366.Skeleton.Neutral.continuous777
#print axioms Erdos366.Skeleton.Neutral.first777
#print axioms Erdos366.Skeleton.Neutral.second777
