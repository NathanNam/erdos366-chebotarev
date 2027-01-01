import SK1571Local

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 5200000
set_option maxRecDepth 18500

omit [IsGalois ℚ E]

theorem reserve1571 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ) (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, reserveDepth d p₀ G ≤ (G:ℝ)^4 := by
  let A := (Finset.univ.lcm fun l => (2:ℕ)^d.depth l : ℕ)
  have grow : Tendsto (fun G : ℕ => (G:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hp.1.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    grow.eventually (eventually_ge_atTop (2*(A:ℝ))),grow.eventually (eventually_gt_atTop 1)]
    with G hs hA hg
  have hg₀ : 0 < (G:ℝ) := zero_lt_one.trans hg
  have hlog : log (G:ℝ) ≤ (G:ℝ) := (log_le_sub_one_of_pos hg₀).trans (sub_le_self _ zero_le_one)
  have hu : log (p₀ G) ≤ 2 * (log G)^3 :=
    ((div_lt_iff₀ (pow_pos (log_pos hg) 3)).mp hs).le
  change (A:ℝ) * log (p₀ G) ≤ (G:ℝ)^4
  calc
    _ ≤ (A:ℝ) * (2 * (G:ℝ)^3) :=
      mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_natCast_nonneg G) hlog 3) (by norm_num))) (by positivity)
    _ = 2*(A:ℝ) * (G:ℝ)^3 := by ring
    _ ≤ (G:ℝ) * (G:ℝ)^3 := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring

theorem logs1571 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ) (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ c : Alphabet d,
      0 < factors (scaledMass d) (reserveDepth d p₀ G) c ∧
      -(G:ℝ)^4 ≤ log (factors (scaledMass d) (reserveDepth d p₀ G) c) := by
  have grow : Tendsto (fun G : ℕ => (G:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have all : ∀ᶠ G : ℕ in atTop, ∀ i, -(scaledMass d i) ≤ (G:ℝ)^4 :=
    Filter.eventually_all.mpr fun i => grow.eventually (eventually_ge_atTop (-(scaledMass d i)))
  filter_upwards [reserve1571 d pr p₀ hp,all] with G hr ha
  rintro (a|a|a)
  · change 0 < exp (scaledMass d a) ∧ _ ≤ log (exp (scaledMass d a))
    rw [log_exp]
    exact ⟨exp_pos _,neg_le.mp (ha a)⟩
  · change 0 < (1:ℝ) ∧ _ ≤ log 1
    rw [log_one]
    exact ⟨zero_lt_one,neg_nonpos.mpr (by positivity)⟩
  · change 0 < exp (-reserveDepth d p₀ G) ∧ _ ≤ log (exp (-reserveDepth d p₀ G))
    rw [log_exp]
    exact ⟨exp_pos _,neg_le_neg hr⟩

theorem terminalDepth1571 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ) (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap))
      (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap), t.length = G-1 →
      ∀ F σ z, F - loss1571 d * (G:ℝ)^5 ≤ depth1557 d p₀ t q i z F σ := by
  filter_upwards [factors1544 d p₀, logs1571 d pr p₀ hp,eventually_ge_atTop 1]
    with G bounds logs hg cap W t q i ht F σ z
  have each (k : slots1557 G) :
      -(loss1571 d * (G:ℝ)^4) ≤ localDepth1557 (matrix1557 d t i k)
        (massTable1557 d p₀ t k) (row1557 d p₀ t q z k) σ := by
    have one (a : Move1493Wide d G cap) (j : Fin (Count d)) :=
      localLower1571 d a.M (factors (scaledMass d) (reserveDepth d p₀ G)) bounds.1
        a.size a.basis bounds.2 (fun c => (logs c).1) (fun c => (logs c).2) j σ
    rcases k with k|k
    · have hk : k.val < t.length := by rw [ht]; exact k.isLt
      have hk' : k.val < t.reverse.length := by simpa only [List.length_reverse] using hk
      simp only [matrix1557,massTable1557,Sum.elim_inl,past1497,List.getElem?_eq_getElem hk',
        ite_eq_left hk]
      exact one t.reverse[k.val] _
    · exact one i _
  have card : Fintype.card (slots1557 G) = G := by
    simp only [slots1557,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  unfold depth1557
  rw [sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  have H := Finset.sum_le_sum (s:=Finset.univ) fun k _ => each k
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at H
  exact le_trans (le_of_eq (by ring)) H

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserve1571
#print axioms Erdos366.Skeleton.Neutral.logs1571
#print axioms Erdos366.Skeleton.Neutral.terminalDepth1571
