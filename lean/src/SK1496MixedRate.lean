import SK1496MixedA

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

variable (r : TestIndex d ⊕ Current d ≃ Fin (Count d))
  (M : Matrix (TestIndex d) (Current d) (𝓞 E))

def chargeMix1496 (p₀ : ℕ → ℕ) (cap : ℝ) (g : ℕ) :=
  (Fintype.card (TestIndex d) : ℝ) * (cap *
    ((Module.finrank ℚ E : ℝ) * Real.log (1 + Real.exp (-reserveDepth d p₀ g))))

omit [IsGalois ℚ E] in
theorem depthMix1496 {pr : Finset Nat.Primes} {p₀ : ℕ → ℕ}
    (hp : splitSequence E pr p₀) :
    Tendsto (reserveDepth d p₀) atTop atTop := by
  have hl : Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp₃ : Tendsto (fun g : ℕ => Real.log (g:ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hl
  have ht : Tendsto (fun g => Real.log (p₀ g)) atTop atTop := by
    refine (hp.1.pos_mul_atTop zero_lt_one hp₃).congr' ?_
    filter_upwards [hp₃.eventually (eventually_gt_atTop 0)] with g h
    exact div_mul_cancel₀ _ h.ne'
  have hn : Finset.univ.lcm (fun l => (2:ℕ)^d.depth l) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by decide)
  exact ht.const_mul_atTop (by exact_mod_cast Nat.pos_of_ne_zero hn)

omit [IsGalois ℚ E] in
theorem rateMix1496 {pr : Finset Nat.Primes} {p₀ : ℕ → ℕ}
    (hp : splitSequence E pr p₀) (cap : ℝ) :
    Tendsto (chargeMix1496 d p₀ cap) atTop (𝓝 0) := by
  have ht : Tendsto (fun g => Real.exp (-reserveDepth d p₀ g)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (depthMix1496 d hp))
  have hl := (ht.const_add (1:ℝ)).log (by norm_num)
  unfold chargeMix1496
  simpa only [add_zero,Real.log_one,mul_zero] using
    (((hl.const_mul (Module.finrank ℚ E : ℝ)).const_mul cap).const_mul
      (Fintype.card (TestIndex d):ℝ))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chargeMix1496
#print axioms Erdos366.Skeleton.Neutral.depthMix1496
#print axioms Erdos366.Skeleton.Neutral.rateMix1496
