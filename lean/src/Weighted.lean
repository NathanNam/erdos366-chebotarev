import PrimeFibers
import LogLimit
import TailBound

namespace Erdos366.MomentProof
open Real NumberField Erdos366.BatchGate Erdos366.LogWindow Erdos366.MomentGate
open Erdos366.MomentLimit Erdos366.MomentTail Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable (E : Type) [Field E] [NumberField E]

def block (t : ℝ) (p : ℕ) :=
  ∑ k ∈ indices t p, coefficient E p k * term E t p k

def keep (P : Finset ℕ) (t : ℝ) (p : ℕ) :=
  if p ∉ P ∧ Split E p then degree E * term E t p 1 else 0

def envelope (P : Finset ℕ) (B : ℝ) (p : ℕ) :=
  if p ∈ P ∪ exceptions E then degree E * B * log p else 0

theorem keep_sum (P : Finset ℕ) (t : ℝ) :
    (∑ p ∈ primes t, keep E P t p) =
      degree E * mainTerm (available E P) (idealRatio E) t := by
  have same : (primes t).filter (fun p => p ∉ P ∧ Split E p) = available E P t := by
    ext p
    simp only [primes,available,Finset.mem_filter,and_assoc]
  unfold keep mainTerm
  rw [← Finset.sum_filter,same,Finset.mul_sum]
  simp only [term,pow_one]

theorem term_nonneg (t : ℝ) (p k : ℕ) : 0 ≤ term E t p k := by
  obtain ⟨_,_,g⟩ := ratio_bounded E
  exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by positivity)) (g _).1

theorem cost_le {B : ℝ} (bound : ∀ u, idealRatio E u ≤ B) {p : ℕ} (hp : p.Prime)
    (t : ℝ) (k : ℕ) :
    coefficient E p k * term E t p k ≤ degree E * B * log p * (1 / (p:ℝ)^k) := by
  calc
    _ ≤ degree E * term E t p k := mul_le_mul_of_nonneg_right
      (coeff_le E hp k) (term_nonneg E t p k)
    _ ≤ degree E * (log p / (p:ℝ)^k * B) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bound _)
        (div_nonneg (Real.log_natCast_nonneg p) (by positivity))) (degree_pos E).le
    _ = _ := by ring

theorem first_gap [IsGalois ℚ E] (P : Finset ℕ) {B : ℝ} (b : 0 < B)
    (bound : ∀ u, idealRatio E u ≤ B) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    0 ≤ coefficient E p 1 * term E t p 1 - keep E P t p ∧
    coefficient E p 1 * term E t p 1 - keep E P t p ≤ envelope E P B p := by
  have dn := (degree_pos E).le
  have ln := Real.log_natCast_nonneg p
  unfold keep envelope
  by_cases he : p ∈ P ∪ exceptions E
  · rw [ite_eq_left he]
    by_cases hs : p ∉ P ∧ Split E p
    · rw [ite_eq_left hs,coeff_split E hp hs.2,sub_self]
      exact ⟨le_rfl,by positivity⟩
    rw [ite_eq_right hs,sub_zero]
    refine ⟨mul_nonneg (coeff_nonneg _ _ _) (term_nonneg _ _ _ _),
      (cost_le E bound hp t 1).trans ?_⟩
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [pow_one]
    exact div_le_one_of_le₀ (by exact_mod_cast hp.one_le) (by positivity)
  · rw [ite_eq_right he,first_coefficient E P hp he]
    split <;> simp

theorem block_bound [IsGalois ℚ E] (P : Finset ℕ) {B : ℝ} (b : 0 < B)
    (bound : ∀ u, idealRatio E u ≤ B) {p : ℕ} {t : ℝ} (hp : p ∈ primes t) :
    0 ≤ block E t p - keep E P t p ∧
    block E t p - keep E P t p ≤
      envelope E P B p + (degree E * B * 2) * (log p / (p:ℝ)^2) := by
  obtain ⟨hpt,h⟩ := in_primes.mp hp
  have mem : 1 ∈ indices t p := (in_indices h).mpr ⟨le_rfl,by rwa [pow_one]⟩
  let F := fun k => coefficient E p k * term E t p k
  let T := (indices t p).erase 1
  have split : block E t p - keep E P t p =
      (coefficient E p 1 * term E t p 1 - keep E P t p) + ∑ k ∈ T, F k := by
    unfold block
    rw [← Finset.add_sum_erase _ _ mem]
    change F 1 + ∑ k ∈ T, F k - keep E P t p = (F 1 - keep E P t p) + ∑ k ∈ T, F k
    ring
  have first := first_gap E P b bound h t
  rw [split]
  refine ⟨add_nonneg first.1 (Finset.sum_nonneg fun k _ =>
    mul_nonneg (coeff_nonneg E p k) (term_nonneg E t p k)),add_le_add first.2 ?_⟩
  have sub : T ⊆ Finset.Icc 2 ⌊exp t⌋₊ := by
    intro k hk
    obtain ⟨ne,mem'⟩ := Finset.mem_erase.mp hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp mem').1
    exact Finset.mem_Icc.mpr ⟨by omega,hi⟩
  have dn := degree_pos E
  have ln := Real.log_natCast_nonneg p
  calc
    _ ≤ ∑ k ∈ T, degree E * B * log p * (1 / (p:ℝ)^k) :=
      Finset.sum_le_sum fun k _ => cost_le E bound h t k
    _ = degree E * B * log p * ∑ k ∈ T, 1 / (p:ℝ)^k := (Finset.mul_sum _ _ _).symm
    _ ≤ degree E * B * log p * (2 / (p:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => by positivity)).trans (geometric p h.two_le _)
    _ = _ := by ring

theorem envelope_total (P : Finset ℕ) (t : ℝ) {B : ℝ} (b : 0 < B) :
    ∑ p ∈ primes t, envelope E P B p ≤
      ∑ p ∈ P ∪ exceptions E, degree E * B * log p := by
  unfold envelope
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.mp h).2)
    (fun p _ _ => ?_)
  exact mul_nonneg (mul_pos (degree_pos E) b).le (Real.log_natCast_nonneg p)

/-- All excluded and ramified first powers, plus every higher rational
power, contribute a bounded remainder after division by exp(t). -/
theorem bounded_remainder [IsGalois ℚ E] (P : Finset ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ logSum E (exp t) / exp t -
        degree E * mainTerm (available E P) (idealRatio E) t ∧
      logSum E (exp t) / exp t - degree E * mainTerm (available E P) (idealRatio E) t ≤ C := by
  obtain ⟨B,b,hb⟩ := ratio_bounded E
  obtain ⟨K,_,hK⟩ := bounded_series
  refine ⟨(∑ p ∈ P ∪ exceptions E, degree E * B * log p) + degree E * B * 2 * K, fun t => ?_⟩
  rw [log_identity,regroup,← keep_sum,← Finset.sum_sub_distrib]
  have h (p : ℕ) (hp : p ∈ primes t) := block_bound E P b (fun u => (hb u).2) hp
  refine ⟨Finset.sum_nonneg (fun p hp => (h p hp).1),?_⟩
  refine (Finset.sum_le_sum fun p hp => (h p hp).2).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (envelope_total E P t b)
    (mul_le_mul_of_nonneg_left (hK _ (fun p hp => (in_primes.mp hp).2.two_le))
      (mul_nonneg (mul_pos (degree_pos E) b).le (by norm_num)))

/-- The weighted limit posed by the preceding package, in the actual
splitting predicate, for an arbitrary finite exceptional set. -/
theorem first_moment [IsGalois ℚ E] (P : Finset ℕ) : FirstMoment E P := by
  obtain ⟨C,h⟩ := bounded_remainder E P
  have small : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lower := (log_limit E).sub small
  rw [sub_zero] at lower
  have squeezed : Tendsto (fun t : ℝ =>
      degree E * mainTerm (available E P) (idealRatio E) t / t) atTop
      (𝓝 (dedekindZeta_residue E)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (log_limit E) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      change logSum E (exp t) / exp t / t - C/t ≤ _
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_comm.mp (h t).2) ht.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact div_le_div_of_nonneg_right (sub_nonneg.mp (h t).1) ht.le
  have pos := degree_pos E
  unfold FirstMoment
  change Tendsto _ atTop (𝓝 (dedekindZeta_residue E / degree E))
  refine (squeezed.div_const (degree E)).congr' (Eventually.of_forall fun t => ?_)
  rw [div_right_comm,mul_div_cancel_left₀ _ pos.ne']

theorem split_prime [IsGalois ℚ E] (P : Finset ℕ) :
    ∃ f : ℝ → ℕ, (∀ᶠ t in atTop, (f t).Prime ∧ f t ∉ P ∧ Split E (f t)) ∧
      Tendsto (fun t => log (f t) / t) atTop (𝓝 1) :=
  choose_prime E P (first_moment E P)

/-- The actual logarithmic scale used by the source. -/
theorem source_prime [IsGalois ℚ E] (P : Finset ℕ) :
    ∃ p : ℕ → ℕ, (∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ P ∧ Split E (p G)) ∧
      Tendsto (fun G => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1) := by
  obtain ⟨f,good,asym⟩ := split_prime E P
  have grow : Tendsto (fun G : ℕ => (log (G:ℝ))^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact ⟨fun G => f ((log (G:ℝ))^3), grow.eventually good, asym.comp grow⟩

end
end Erdos366.MomentProof
