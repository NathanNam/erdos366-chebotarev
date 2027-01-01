import SK1544Gamma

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
open scoped BigOperators
open Real Module
set_option maxHeartbeats 5000000

def tariffCap1544 : ℝ :=
  (Count d:ℝ) * (2 * (finrank ℚ E:ℝ) + 3 * (Fintype.card (E →ₐ[ℚ] ℂ):ℝ))

theorem combined1544 (g : ℕ) (hg : 1 ≤ g) (w s z m a b : ℝ)
    (hW : w ≤ 2*(g:ℝ)^100) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ≤ ((g-1:ℕ):ℝ)*(b*(3*(g:ℝ)^4))) (hz : z ≤ b*(3*(g:ℝ)^4)) :
    a * (w - m) + s + z ≤ (2*a + 3*b)*(g:ℝ)^100 := by
  have he : (g:ℝ)^5 ≤ (g:ℝ)^100 := pow_le_pow_right₀ (by exact_mod_cast hg) (by decide)
  rw [Nat.cast_sub hg,Nat.cast_one] at hs
  calc
    _ ≤ a * (2*(g:ℝ)^100) + ((g:ℝ)-1)*(b*(3*(g:ℝ)^4)) + b*(3*(g:ℝ)^4) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left ((sub_le_self w hm).trans hW) ha) hs) hz
    _ = 2*a*(g:ℝ)^100 + 3*b*(g:ℝ)^5 := by ring
    _ ≤ _ := by rw [add_mul (2*a)]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))

omit [IsGalois ℚ E] in
theorem tariff1544 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (scale : Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1)) :
    0 ≤ tariffCap1544 d ∧
    ∀ᶠ G : ℕ in atTop, ∀ {cap : ℝ} (t : List (Move1493Wide d G cap))
      (q : Array1497Wide d p₀ t (baseWidth1514 d pr p₀ G)) (i : Move1493Wide d G cap) (l : ℕ),
      let r := asFactors1497Wide d p₀ pr t q
      ∀ z, tariff1493 d q.p p₀ i.M (r.width l) z ≤ tariffCap1544 d * (G:ℝ)^100 := by
  refine ⟨by unfold tariffCap1544; positivity,?_⟩
  filter_upwards [selected1544 d p₀, eventually_ge_atTop 1,
    scale.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with G uni hg lim cap t q i l
  intro r z
  have hg₀ : 0 < G := hg
  have high : baseWidth1514 d pr p₀ G ≤ 2*(G:ℝ)^100 :=
    ((div_lt_iff₀ (by positivity : 0 < (G:ℝ)^100)).mp lim).le
  let D := (Fintype.card (E →ₐ[ℚ] ℂ):ℝ) * (3*(G:ℝ)^4)
  have price (k : Fin (G-1)) (c : Alphabet d) : prices1497Wide d p₀ t k c ≤ D := by
    unfold prices1497Wide
    rcases pastCases1497 (untouched1493 (G:=G) d p₀)
      (fun x : Move1493Wide d G cap => selectedWidth187 d p₀ G x.M ∘
        (reserveOrder187 d).symm) t k.val with h | ⟨x,h⟩
    · rw [h]
      have hd : 0 ≤ reserveDepth d p₀ G := by
        unfold reserveDepth
        exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
      have hn : 0 ≤ D := by dsimp [D]; positivity
      rcases c with c|c|c
      · exact hn
      · exact hn
      · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hd).trans hn
    · rw [h]
      exact uni x.M x.size _
  have hs : (∑ k, prices1497Wide d p₀ t k (q.word z.1 k)) ≤ ((G-1:ℕ):ℝ)*D := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) fun k _ => price k (q.word z.1 k)
  unfold tariff1493 tariffCap1544
  rw [mul_assoc (Count d : ℝ)]
  exact mul_le_mul_of_nonneg_left (combined1544 G hg _ _ _ _ (finrank ℚ E)
    (Fintype.card (E →ₐ[ℚ] ℂ)) high (log_natCast_nonneg (modulus pr l))
    (by positivity) (by positivity) hs (uni i.M i.size z.2)) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tariffCap1544
#print axioms Erdos366.Skeleton.Neutral.combined1544
#print axioms Erdos366.Skeleton.Neutral.tariff1544
