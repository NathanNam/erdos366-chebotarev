import SK1684Depth
import SK1578End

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
set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
omit [IsGalois ℚ E]

theorem room1684 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)
    (hp : splitSequence E pr p₀) (n : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap))
      (q : Array1497Wide d p₀ t W) (p : ℕ), (G:ℝ)^6/2 ≤ log p →
      log p ≤ (G:ℝ)^6 + 1 + Erdos366.UniformStep.grain G →
      ∀ l : ℕ, l ≤ G^40 → ∀ F : ℝ, baseWidth1514 d pr p₀ G ≤ F →
      ∀ {I : Type} (ι : I → Alphabet d) z σ (h R : ℝ), 0 ≤ h → 0 < R → log R ≤ (G:ℝ)^6 →
        0 ≤ span1682 d p₀ t q F ι z σ + h - log (modulus pr l) ∧
        ModO.repConstant (RingOfIntegers.basis E) * ((p:ℝ)^n * R) ≤
          exp (span1682 d p₀ t q F ι z σ + h - log (modulus pr l)) := by
  let C := ModO.repConstant (RingOfIntegers.basis E)
  let A := loss1571 d + 2
  have grow : Tendsto (fun G : ℕ => (G:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lower1684 d pr p₀ hp, grow.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop
      (2*(A + log (modulus pr 1) + C + 3*((n+2:ℕ):ℝ)))),
    (initial1514 d pr p₀ hp).1.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with G low hg hK hb cap W t q p hlo hhi l hl F hF I ι z σ h R hh hR hlog
  have home : (G:ℝ)^100 / 2 ≤ baseWidth1514 d pr p₀ G := by
    have hle := (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hg) 100)).mp hb
    linarith only [hle]
  have hD : (G:ℝ)^100 / 2 - A * (G:ℝ)^5 ≤ span1682 d p₀ t q F ι z σ + h :=
    ((sub_le_sub (home.trans hF) le_rfl).trans (low t q F ι z σ)).trans (le_add_of_nonneg_right hh)
  obtain ⟨h0,hub⟩ := room1571 (G:=G) pr A C (n+2) (by unfold A loss1571; positivity)
    (ModO.repConstant_nonneg _) hg hK p l hhi hl _ hD
  have hp' : 0 < (p:ℝ) := by
    by_contra! hz
    rw [le_antisymm hz (Nat.cast_nonneg p),log_zero] at hlo
    linarith only [hlo,one_le_pow₀ (n:=6) hg]
  have aux : R ≤ (p:ℝ)^2 := by
    apply (log_le_log_iff hR (pow_pos hp' 2)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [hlo,hlog]
  refine ⟨h0,le_trans ?_ hub⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux (by positivity))
    (ModO.repConstant_nonneg _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.room1684
