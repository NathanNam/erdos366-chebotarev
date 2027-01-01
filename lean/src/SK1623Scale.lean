import SK1571End
import SK1585Prime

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
open Real
omit [IsGalois ℚ E]
set_option maxHeartbeats 950000
set_option maxRecDepth 14500

theorem scales1623 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop,
      baseWidth1514 d pr p₀ G ≤ 2*(G:ℝ)^100 ∧
      0 ≤ reserveDepth d p₀ G ∧ reserveDepth d p₀ G ≤ (G:ℝ)^4 ∧
      ∀ l : ℕ, l ≤ 2*G^40 →
        log (modulus pr l) + reserveDepth d p₀ G ≤ baseWidth1514 d pr p₀ G - (G:ℝ)^5 := by
  obtain ⟨scale,start⟩ := initial1514 d pr p₀ hp
  have grow : Tendsto (fun G : ℕ => (G:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [start,reserve1571 d pr p₀ hp,
    scale.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    scale.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    grow.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop (2*(2*log (modulus pr 1) + 2)))]
    with G init depth lo hi hg hk
  have hpos : 0 < (G:ℝ)^100 := pow_pos (zero_lt_one.trans_le hg) _
  refine ⟨((div_lt_iff₀ hpos).mp hi).le,init.2.1,depth,?_⟩
  intro l hl
  have hl' : log (modulus pr l) ≤ 2*log (modulus pr 1)*(G:ℝ)^40 := by
    have hm : modulus pr l = (modulus pr 1)^l := by simp only [modulus,pow_one]
    have hcast : (l:ℝ) ≤ 2*(G:ℝ)^40 := by exact_mod_cast hl
    rw [hm,Nat.cast_pow,log_pow]
    exact (mul_le_mul_of_nonneg_right hcast (log_natCast_nonneg _)).trans_eq (by ring)
  have large := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (G:ℝ)^40)
  have big : (G:ℝ)*(G:ℝ)^40 ≤ (G:ℝ)^100 := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hg (by decide)
  have four := pow_le_pow_right₀ hg (show 4 ≤ 40 by decide)
  have five := pow_le_pow_right₀ hg (show 5 ≤ 40 by decide)
  linarith only [hl',depth,(lt_div_iff₀ hpos).mp lo,large,big,four,five]

theorem entries1623 {cap : ℝ} (t : List (Move1493Wide d G cap))
    (i : Fin (G-1)) (a b : Alphabet d) (φ : E →+* ℂ) :
    ‖φ (grid1498Wide d t i a b : E)‖ ≤ exp ((G:ℝ)^4) := by
  unfold grid1498Wide
  rcases pastCases1497 (1 : Matrix (Alphabet d) (Alphabet d) (𝓞 E))
      (fun m : Move1493Wide d G cap => reorder1498 d m.M) t i.val with h | ⟨m,h⟩
  · rw [h,Matrix.one_apply]
    split
    · simpa only [map_one,norm_one] using (one_le_exp (by positivity : 0 ≤ (G:ℝ)^4))
    · simpa only [map_zero,norm_zero] using (exp_pos ((G:ℝ)^4)).le
  · rw [h]
    exact m.size ((reserveOrder187 d).symm a) b φ.toRatAlgHom

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scales1623
#print axioms Erdos366.Skeleton.Neutral.entries1623
