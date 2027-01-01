import BQ78Degree
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos366.LogWindow
open Filter Topology Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Normalized contribution from the first powers of primes retained in S. -/
def mainTerm (S : ℝ → Finset ℕ) (a : ℝ → ℝ) (t : ℝ) :=
  ∑ p ∈ S t, (log p / p) * a (t - log p)

variable {S : ℝ → Finset ℕ} {a : ℝ → ℝ} {c l : ℝ}

theorem stable_factor (hc : 0 < c) (ha : Tendsto a atTop (𝓝 c))
    {r : ℝ} (hr : r < 1) : ∃ M : ℝ, ∀ u ≥ M, ∀ v ≥ M, r * a u ≤ a v := by
  have lt : r*c < c := by nlinarith
  obtain ⟨d,h₁,h₂⟩ := exists_between lt
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((ha.const_mul r).eventually (gt_mem_nhds h₁)).and (ha.eventually (lt_mem_nhds h₂)))
  exact ⟨M,fun u hu v hv => ((hM u hu).1.trans (hM v hv).2).le⟩

theorem scaled_gap (hl : 0 < l) (ht : Tendsto (fun t => mainTerm S a t / t) atTop (𝓝 l))
    {b r : ℝ} (hb : 0 < b) (hbr : b < r) :
    ∀ᶠ t in atTop, mainTerm S a (b*t) < r * mainTerm S a t := by
  have small := (ht.comp (tendsto_id.const_mul_atTop hb)).const_mul b
  have big := ht.const_mul r
  obtain ⟨q,h₁,h₂⟩ := exists_between (mul_lt_mul_of_pos_right hbr hl)
  filter_upwards [small.eventually (gt_mem_nhds h₁),big.eventually (lt_mem_nhds h₂),
    eventually_gt_atTop (0:ℝ)] with t h k tpos
  have cmp : b * (mainTerm S a (b*t)/(b*t)) < r * (mainTerm S a t / t) := lt_trans h k
  field_simp at cmp
  exact cmp

/-- S is an initial segment by log size. The normalized prime convolution
has a positive linear slope. No estimate for primes in a dyadic interval. -/
theorem log_window
    (cut : ∀ t u, u ≤ t → S u = (S t).filter (fun p : ℕ => log p ≤ u))
    (hc : 0 < c) (ha : Tendsto a atTop (𝓝 c))
    (hl : 0 < l) (ht : Tendsto (fun t => mainTerm S a t / t) atTop (𝓝 l))
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ t in atTop, ∃ p ∈ S t, d*t < log p := by
  obtain ⟨b,hdb,hb⟩ := exists_between hd'
  obtain ⟨r,hbr,hr⟩ := exists_between hb
  obtain ⟨M,hM⟩ := stable_factor hc ha hr
  filter_upwards [scaled_gap hl ht (hd.trans hdb) hbr,
    (tendsto_id.const_mul_atTop (sub_pos.mpr hdb)).eventually (eventually_ge_atTop M),
    eventually_gt_atTop (0:ℝ)] with t gap large hpos
  by_contra! neg
  have large' : M ≤ (b-d)*t := large
  have bt : b*t ≤ t := by nlinarith
  have same : S (b*t) = S t := by
    rw [cut t _ bt]
    exact Finset.filter_true_of_mem fun p hp => (neg p hp).trans (by nlinarith)
  apply (not_le.mpr gap)
  unfold mainTerm
  rw [same,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have h := neg p hp
  have lp : 0 ≤ log p := by
    by_cases h0 : p = 0
    · simp [h0]
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hM _ (by linarith) _ (by linarith)) (div_nonneg lp (Nat.cast_nonneg p))

def pick (S : ℝ → Finset ℕ) (t : ℝ) :=
  (insert 1 (S t)).max' (Finset.insert_nonempty _ _)

theorem pick_large
    (cut : ∀ t u, u ≤ t → S u = (S t).filter (fun p : ℕ => log p ≤ u))
    (hc : 0 < c) (ha : Tendsto a atTop (𝓝 c))
    (hl : 0 < l) (ht : Tendsto (fun t => mainTerm S a t / t) atTop (𝓝 l))
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ t in atTop, pick S t ∈ S t ∧ d < log (pick S t) / t ∧ log (pick S t) / t ≤ 1 := by
  filter_upwards [log_window cut hc ha hl ht hd hd', eventually_gt_atTop (0:ℝ)] with t h tpos
  obtain ⟨p,hp,large⟩ := h
  have nz : p ≠ 0 := by
    intro h0
    rw [h0,Nat.cast_zero,log_zero] at large
    exact not_lt.mpr (mul_pos hd tpos).le large
  have le : p ≤ pick S t := Finset.le_max' _ _ (Finset.mem_insert_of_mem hp)
  have lt : d*t < log (pick S t) :=
    large.trans_le (log_le_log (by positivity) (by exact_mod_cast le))
  have mem : pick S t ∈ S t := by
    have m : pick S t ∈ insert 1 (S t) := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp m with eq|ok
    · rw [eq,Nat.cast_one,log_one] at lt
      exact (not_lt.mpr (mul_pos hd tpos).le lt).elim
    · exact ok
  refine ⟨mem,(lt_div_iff₀ tpos).mpr lt,(div_le_iff₀ tpos).mpr ?_⟩
  rw [one_mul]
  have m := mem
  rw [cut t t le_rfl] at m
  exact (Finset.mem_filter.mp m).2

theorem log_scale
    (cut : ∀ t u, u ≤ t → S u = (S t).filter (fun p : ℕ => log p ≤ u))
    (hc : 0 < c) (ha : Tendsto a atTop (𝓝 c))
    (hl : 0 < l) (ht : Tendsto (fun t => mainTerm S a t / t) atTop (𝓝 l)) :
    (∀ᶠ t in atTop, pick S t ∈ S t) ∧
    Tendsto (fun t => log (pick S t) / t) atTop (𝓝 1) := by
  have half := pick_large cut hc ha hl ht (d:=1/2) (by norm_num) (by norm_num)
  refine ⟨half.mono (fun t h => h.1),tendsto_order.2 ⟨?_,?_⟩⟩
  · intro u hu
    obtain ⟨d,hud,hd⟩ := exists_between (max_lt hu zero_lt_one)
    exact (pick_large cut hc ha hl ht (lt_of_le_of_lt (le_max_right _ _) hud) hd).mono
      fun _ h => lt_trans (lt_of_le_of_lt (le_max_left _ _) hud) h.2.1
  · intro u hu
    exact half.mono fun _ h => h.2.2.trans_lt hu

end
end Erdos366.LogWindow
#print axioms Erdos366.LogWindow.stable_factor
#print axioms Erdos366.LogWindow.scaled_gap
#print axioms Erdos366.LogWindow.log_window
#print axioms Erdos366.LogWindow.pick_large
#print axioms Erdos366.LogWindow.log_scale

namespace Erdos366.LogWindow
open Filter Topology Real Module NumberField Erdos366.BatchGate
open scoped Classical nonZeroDivisors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable (E : Type) [Field E] [NumberField E] (P : Finset ℕ)

def idealRatio (t : ℝ) : ℝ :=
  (Nat.card {I : (Ideal (𝓞 E))⁰ // Ideal.absNorm (I : Ideal (𝓞 E)) ≤ exp t} : ℝ) / exp t

theorem ideal_limit : Tendsto (idealRatio E) atTop (𝓝 (dedekindZeta_residue E)) :=
  (NumberField.Ideal.tendsto_norm_le_div_atTop₀ E).comp Real.tendsto_exp_atTop

def available (t : ℝ) :=
  (Finset.range (⌊exp t⌋₊ + 1)).filter fun p => Nat.Prime p ∧ p ∉ P ∧ Split E p

theorem in_available (t : ℝ) (p : ℕ) :
    p ∈ available E P t ↔ log p ≤ t ∧ Nat.Prime p ∧ p ∉ P ∧ Split E p := by
  rw [available,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (exp_pos t).le]
  constructor
  · rintro ⟨h,hp,hP,hs⟩
    exact ⟨(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr h,hp,hP,hs⟩
  · rintro ⟨h,hp,hP,hs⟩
    exact ⟨(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ) < p)).mp h,hp,hP,hs⟩

theorem available_cut (t u : ℝ) (h : u ≤ t) :
    available E P u = (available E P t).filter (fun p : ℕ => log p ≤ u) := by
  ext p
  rw [Finset.mem_filter,in_available,in_available]
  exact ⟨fun q => ⟨⟨q.1.trans h,q.2⟩,q.1⟩,fun q => ⟨q.2,q.1.2⟩⟩

/-- The one remaining analytic input here concerns an average over all
first powers, with the actual normalized ideal counts as weights. -/
def FirstMoment : Prop :=
  Tendsto (fun t => mainTerm (available E P) (idealRatio E) t / t)
    atTop (𝓝 (dedekindZeta_residue E / finrank ℚ E))

theorem choose_prime (h : FirstMoment E P) :
    ∃ f : ℝ → ℕ, (∀ᶠ t in atTop, (f t).Prime ∧ f t ∉ P ∧ Split E (f t)) ∧
      Tendsto (fun t => log (f t) / t) atTop (𝓝 1) := by
  have pos : 0 < dedekindZeta_residue E / finrank ℚ E :=
    div_pos (dedekindZeta_residue_pos E) (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := E))
  obtain ⟨mem,lim⟩ := log_scale (available_cut E P) (dedekindZeta_residue_pos E)
    (ideal_limit E) pos h
  exact ⟨pick (available E P),mem.mono (fun t ht => ((in_available E P t _).mp ht).2),lim⟩

end
end Erdos366.LogWindow
#print axioms Erdos366.LogWindow.ideal_limit
#print axioms Erdos366.LogWindow.in_available
#print axioms Erdos366.LogWindow.available_cut
#print axioms Erdos366.LogWindow.choose_prime
#print axioms Erdos366.LogWindow.mainTerm
#print axioms Erdos366.LogWindow.pick
#print axioms Erdos366.LogWindow.idealRatio
#print axioms Erdos366.LogWindow.available
#print axioms Erdos366.LogWindow.FirstMoment
