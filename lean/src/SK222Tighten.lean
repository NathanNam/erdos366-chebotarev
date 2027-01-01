import SK222Flag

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


open OAI.NumberTheory.Beal.NeutralSubstitution Real
variable (T : Family E) (σ : Gal(E/ℚ))

theorem flagScale222 {ε : ℝ} (hε : 0 < ε) (q : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      let ρ := exp δ
      let s := ρ^j
      ∃ k : ℕ, s*((ρ-1)*ρ*B) ≤ k ∧ (k:ℝ)*log q ≤ s*ε := by
  let f : ℝ → ℝ := fun δ => ((exp δ-1)*exp δ*B)*log q
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hs : f 0 < ε/2 := by rw [hf0]; exact half_pos hε
  obtain ⟨a,ha,hh⟩ := Metric.eventually_nhds_iff.mp ((hf.tendsto 0).eventually (gt_mem_nhds hs))
  refine ⟨a,ha,fun δ hδ => ?_⟩
  have hd : dist δ 0 < a := by simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ.1] using hδ.2
  have hsmall : f δ < ε/2 := hh hd
  have hr := one_lt_exp_iff.mpr hδ.1
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_ge_atTop (log q / (ε/2)))] with j hj
  let s := (exp δ)^j
  let r := s*((exp δ-1)*exp δ*B)
  have hr0 : 0 ≤ r := mul_nonneg (pow_nonneg (exp_pos _).le _)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.le) (exp_pos _).le) hB)
  refine ⟨⌈r⌉₊, Nat.le_ceil _, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hr0).le (log_natCast_nonneg q)
  have h2 : log q ≤ s*(ε/2) := (div_le_iff₀ (half_pos hε)).mp hj
  have h3 : r * log q ≤ s*(ε/2) := by
    dsimp only [r]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsmall.le (pow_nonneg (exp_pos _).le _)
  change (⌈r⌉₊ : ℝ)*log q ≤ s*ε
  linarith only [h1,h2,h3]

omit [IsGalois ℚ E] in
/-- One scalar tightens every flag in a band, for a vanishing
fraction of the archimedean budget. -/
theorem tighten222 (hT : Wdata x y T) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      let ρ := Real.exp δ
      let s := ρ^j
      ∃ c : E, c ≠ 0 ∧ (∀ v : FinPlace E, v.abv c ≤ 1) ∧
        (∀ v : InfinitePlace E, v c ≤ Real.exp (s*ε)) ∧
        ∀ (p : Nat.Primes) (v : PPlace E p.val) (z : Row E),
          (weighted221 T σ p v s ρ).Contains v.val z →
          (weighted221 T σ p v (ρ*s) ρ).Contains v.val (c • z) := by
  obtain ⟨q,hq,B,hB,hbase⟩ := flagBase222 T hT
  obtain ⟨a,ha,h⟩ := flagScale222 hε q hB
  refine ⟨a,ha,fun δ hδ => ?_⟩
  have hr := one_lt_exp_iff.mpr hδ.1
  filter_upwards [h δ hδ] with j hj
  let ρ := exp δ
  let s := ρ^j
  have hs : 0 ≤ s := pow_nonneg (exp_pos _).le _
  obtain ⟨k,hk,he⟩ := hj
  have hq0 : 0 < q := hq
  have hc (v : FinPlace E) : v.abv ((q:E)^k) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ (v.abv.nonneg _) (smallInt222 v q)
  refine ⟨(q:E)^k,pow_ne_zero _ (Nat.cast_ne_zero.mpr hq0.ne'),hc,?_,?_⟩
  · intro v
    rw [map_pow,InfinitePlace.map_natCast]
    exact le_trans (le_of_eq (by rw [exp_nat_mul,exp_log (Nat.cast_pos.mpr hq0)] :
      (q:ℝ)^k = exp ((k:ℝ)*log q))) (exp_le_exp.mpr he)
  intro p v z hz
  apply flagMove222 T σ hs hr.le p v (hT.1 p v).2.1 _ hz
  by_cases hw : (T p v).w = 0
  · simpa only [hw, zero_div, mul_zero, zero_mul, neg_zero, exp_zero] using hc v.val
  obtain ⟨hd,hw'⟩ := hbase p v hw
  refine (primePower222 p v q k hd).trans (exp_le_exp.mpr (neg_le_neg ?_))
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw'
    (mul_nonneg (sub_nonneg.mpr hr.le) (exp_pos _).le)) hs).trans hk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flagScale222
#print axioms Erdos366.Skeleton.Neutral.tighten222
