import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos366.LeafScale
open Filter Real
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Batch size with the ceiling in the source. -/
def batch (G : ℕ) : ℕ := ⌈exp ((log G)^2)⌉₊

/-- Round down to the previous multiple of the denominator of the shares. -/
def digits (e d₀ G : ℕ) : ℕ := (batch G / (4*e*d₀)) * d₀

theorem batch_pos (G : ℕ) : (0:ℝ) < batch G :=
  lt_of_lt_of_le (exp_pos _) (Nat.le_ceil _)

theorem log_batch (G : ℕ) :
    (log G)^2 ≤ log (batch G) ∧ log (batch G) ≤ (log G)^2 + 1 := by
  have hb := batch_pos G
  have h1 : 1 ≤ exp ((log G)^2) := one_le_exp (sq_nonneg _)
  constructor
  · exact (le_log_iff_exp_le hb).2 (Nat.le_ceil _)
  · rw [log_le_iff_le_exp hb, exp_add]
    have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by nlinarith)

theorem log_top : Tendsto (fun G : ℕ => log G) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem batch_top : Tendsto (fun G => (batch G:ℝ)) atTop atTop := by
  have h : Tendsto (fun G : ℕ => exp ((log G)^2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp log_top)
  exact tendsto_atTop_mono (fun G => Nat.le_ceil _) h

variable {e d₀ : ℕ}

theorem multiple (e d₀ G : ℕ) : d₀ ∣ digits e d₀ G :=
  dvd_mul_left _ _

theorem rounded {e d₀ : ℕ} (he : 0 < e) (h₀ : 0 < d₀) (G : ℕ) :
    1 / (4*(e:ℝ)) - d₀ / (batch G:ℝ) ≤ (digits e d₀ G:ℝ) / batch G ∧
    (digits e d₀ G:ℝ) / batch G ≤ 1 / (4*(e:ℝ)) := by
  have hb := batch_pos G
  have m : 0 < (4:ℝ)*e := by positivity
  have lo : batch G ≤ (digits e d₀ G + d₀) * (4*e) := by
    refine le_trans (Nat.lt_div_mul_add (a := batch G) (b := 4*e*d₀) (by positivity)).le ?_
    unfold digits
    exact le_of_eq (by ring)
  have hi : digits e d₀ G * (4*e) ≤ batch G := by
    unfold digits
    rw [mul_assoc, mul_comm d₀]
    exact Nat.div_mul_le_self _ _
  constructor
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ m hb, one_mul]
    exact_mod_cast lo
  · rw [div_le_div_iff₀ hb m,one_mul]
    exact_mod_cast hi

/-- This is the exact asymptotic d ~ b/(4e) for the rounded choice. -/
theorem digits_ratio (he : 0 < e) (h₀ : 0 < d₀) :
    Tendsto (fun G => (digits e d₀ G:ℝ) / batch G) atTop (𝓝 (1 / (4*(e:ℝ)))) := by
  have h : Tendsto (fun G => (d₀:ℝ) / batch G) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop batch_top
  have left := (tendsto_const_nhds (x := 1 / (4*(e:ℝ)))).sub h
  rw [sub_zero] at left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le left tendsto_const_nhds
    (fun G => (rounded he h₀ G).1) (fun G => (rounded he h₀ G).2)

def high (e d₀ : ℕ) (c : ℝ) (p : ℕ → ℕ) (G : ℕ) :=
  (c * (digits e d₀ G:ℝ) / (batch G:ℝ)) * log (p G)

variable {c : ℝ} {p : ℕ → ℕ}

theorem high_ratio (he : 0 < e) (h₀ : 0 < d₀) (c : ℝ)
    (hp : Tendsto (fun G => log (p G) / (log G)^3) atTop (𝓝 1)) :
    Tendsto (fun G => high e d₀ c p G / (log G)^3) atTop (𝓝 (c / (4*(e:ℝ)))) := by
  have h := ((digits_ratio he h₀).const_mul c).mul hp
  rw [mul_one, ← mul_div_assoc, mul_one] at h
  simpa only [high,mul_div_assoc] using h

/-- Separation, logarithmic size and shrinkage scales for every fixed
positive share. Integrality of c*d is handled separately by divisibility. -/
theorem eventually_high (he : 0 < e) (h₀ : 0 < d₀) (hc : 0 < c) (hc' : c ≤ 1)
    (hp : Tendsto (fun G => log (p G) / (log G)^3) atTop (𝓝 1)) :
    ∀ᶠ G in atTop, 0 < digits e d₀ G ∧ d₀ ∣ digits e d₀ G ∧
      0 < c * (digits e d₀ G:ℝ) ∧ c * (digits e d₀ G:ℝ) ≤ batch G ∧
      2*(log G)^2 ≤ high e d₀ c p G ∧
      e * high e d₀ c p G ≤ log (p G) / 2 ∧
      log (p G) ≤ 2*(log G)^3 := by
  have hE : (1:ℝ) ≤ e := by exact_mod_cast he
  have pos : 0 < c / (4*(e:ℝ)) := by positivity
  obtain ⟨a,ha,ha'⟩ := exists_between pos
  filter_upwards [(high_ratio he h₀ c hp).eventually (lt_mem_nhds ha'),
    hp.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    log_top.eventually (eventually_gt_atTop (2/a)),
    log_top.eventually (eventually_gt_atTop (0:ℝ))] with G h lo L Lpos
  have cube : 0 < (log G)^3 := by positivity
  have grow : 2*(log G)^2 ≤ high e d₀ c p G := by
    have m := (div_lt_iff₀ ha).mp L
    have n := (lt_div_iff₀ cube).mp h
    nlinarith [mul_lt_mul_of_pos_right m (pow_pos Lpos 2)]
  have hb := batch_pos G
  have dpos : 0 < digits e d₀ G := by
    by_contra! bad
    have z := Nat.eq_zero_of_le_zero bad
    simp [high,z] at grow
    nlinarith
  have u := (rounded he h₀ G).2
  have cap : (digits e d₀ G:ℝ) * (4*e) ≤ batch G := by
    simpa only [one_mul] using (div_le_div_iff₀ hb (by positivity : (0:ℝ)<4*e)).mp u
  have cd := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) (digits e d₀ G))
  rw [one_mul] at cd
  refine ⟨dpos,multiple _ _ _,by positivity,?_,grow,?_,((div_lt_iff₀ cube).mp lo).le⟩
  · exact cd.trans (le_trans (le_mul_of_one_le_right (by positivity) (by linarith : (1:ℝ)≤4*e)) cap)
  · have mid : e * (c * (digits e d₀ G:ℝ) / (batch G:ℝ)) ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ hb]
      nlinarith [mul_le_mul_of_nonneg_left cd (Nat.cast_nonneg (α:=ℝ) e)]
    unfold high
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right mid (Real.log_natCast_nonneg _)).trans_eq (by ring)

/-- If c*d₀ is the integer a, this same asymptotic choice supplies an
integer r at every G. The conclusion has the width used in Scales. -/
theorem integral_leaf (he : 0 < e) (h₀ : 0 < d₀) (hc : 0 < c) (hc' : c ≤ 1)
    {a : ℕ} (ha : c*d₀ = (a:ℝ))
    (hp : Tendsto (fun G => log (p G) / (log G)^3) atTop (𝓝 1)) :
    ∀ᶠ G in atTop, ∃ r : ℕ, 0 < r ∧ r ≤ batch G ∧
      (r:ℝ) = c * (digits e d₀ G:ℝ) ∧
      2*(log G)^2 ≤ ((r:ℝ) / batch G)*log (p G) ∧
      e * (((r:ℝ) / batch G)*log (p G)) ≤ log (p G) / 2 ∧
      log (p G) ≤ 2*(log G)^3 := by
  filter_upwards [eventually_high he h₀ hc hc' hp] with G h
  obtain ⟨_,⟨k,hk⟩,pos,cap,lo,hi,lp⟩ := h
  have hR : ((a*k:ℕ):ℝ) = c * (digits e d₀ G:ℝ) := by
    rw [hk,Nat.cast_mul,Nat.cast_mul,← mul_assoc,ha]
  refine ⟨a*k,?_,?_,hR,?_,?_,lp⟩
  · rw [← hR] at pos
    exact_mod_cast pos
  · rw [← hR] at cap
    exact_mod_cast cap
  · rw [hR]
    exact lo
  · rw [hR]
    exact hi

end
end Erdos366.LeafScale
#print axioms Erdos366.LeafScale.batch
#print axioms Erdos366.LeafScale.digits
#print axioms Erdos366.LeafScale.batch_pos
#print axioms Erdos366.LeafScale.log_batch
#print axioms Erdos366.LeafScale.log_top
#print axioms Erdos366.LeafScale.batch_top
#print axioms Erdos366.LeafScale.multiple
#print axioms Erdos366.LeafScale.rounded
#print axioms Erdos366.LeafScale.digits_ratio
#print axioms Erdos366.LeafScale.high
#print axioms Erdos366.LeafScale.high_ratio
#print axioms Erdos366.LeafScale.eventually_high
#print axioms Erdos366.LeafScale.integral_leaf
