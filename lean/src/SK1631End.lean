import SK1623End
import SK1630End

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


open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem uniformShift1631 (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    {I : Type} [Fintype I] [Nonempty I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d p i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  filter_upwards [live1623 d sys p₀ pr cap Z C shape current hp hc K (I:=I) T he,
    packetError1630 d sys p₀ pr cap Z C shape current hp rep hC,
    eventually_ge_atTop 2] with G sh packet hG r sharp t ht j p i l hl
  refine sh r sharp t ht j i l hl ?_
  intro b hb a c
  have hg : (2:ℝ) ≤ G := by exact_mod_cast hG
  have hz : b ≤ (G:ℝ)^250 := calc
    b ≤ 2 * (G:ℝ)^6 := hb.2
    _ ≤ (G:ℝ) * (G:ℝ)^6 := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (G:ℝ)^7 := by ring
    _ ≤ (G:ℝ)^250 := pow_le_pow_right₀ (by linarith) (by decide)
  exact (packet r t ht j l hl b ⟨hb.1,hz⟩ a (i c)).trans
    ((show (6:ℝ) ≤ 2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hg _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniformShift1631
