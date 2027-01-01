import SK1762Live
import SK1762Bridge
import SK1598Tap
import SK1595End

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
open scoped BigOperators NNRat
omit [IsGalois ℚ E]
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000

theorem packetMean1762 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
    (∀ b p, let c := fromFrame1505 (r.F b p); ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x) →
    ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
    let q := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
    ∀ a i l, squareMean d q a i l ≤
        Real.exp (2 * (omega d q a i l + GainLink.fieldDisc E / 2 -
          Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny m G)) := by
  filter_upwards [liveMean1762 d sys p₀ pr cap Z C shape current seq m]
    with G h r hu t ht j
  intro q a i l
  have hv := h r t ht j a (.inl i) l
  rw [currentWidth1762 d q (hc q rfl)] at hv
  exact (back1762 d sys p₀ pr cap Z C shape current r hu t ht j a i l).trans_le hv

local notation "D₀" => blank1593 d (Extra (Padded d))

theorem selectedMean1762 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G),
    (∀ b p, let c := fromFrame1505 (r.F b p); ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x) →
    ∀ (t : List (Move1493Wide D₀ G cap)), t.length < G → ∀ j : Fin (G^2),
    let q := separated1598 d (retain1595 d (Extra (Padded d))
      (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)
    ∀ a i l, squareMean d q a i l ≤
        Real.exp (2 * (omega d q a i l + GainLink.fieldDisc E / 2 -
          Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny m G)) := by
  filter_upwards [packetMean1762 D₀ sys p₀ pr cap Z C shape current seq hc m]
    with G h r hu t ht j
  intro q a i l
  have hv := h r hu t ht j a (padded1595 d (Extra (Padded d)) i) l
  rcases i with i|w <;> exact hv

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.packetMean1762
#print axioms Erdos366.Skeleton.Neutral.selectedMean1762
