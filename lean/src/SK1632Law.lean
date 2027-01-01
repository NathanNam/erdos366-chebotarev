import SK1632Subset
import SK1603End
import SK1597Witness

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
open Erdos366.PacketCosts
open scoped NumberField
set_option maxHeartbeats 1250000
set_option maxRecDepth 16384

def spectral720 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
    {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
    (d : Presentation x y P S L n)
    (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L) (K : ℝ),
    splitSequence E pr p₀ → Represents sys Z → 1 ≤ C → 0 < cap →
    selection1591 d sys p₀ pr cap Z C shape current
      (fun _ r => sharpRun1552 d sys p₀ pr cap Z C shape current K r) →
    ∃ q : ∀ G : ℕ, Fin (G^2) → Plan d G,
      (∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 d sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide d G cap)),
        sharpRun1552 d sys p₀ pr cap Z C shape current K r ∧ t.length < G ∧
        ∀ j, q G j = (schedule1530 d sys p₀ pr cap Z C shape current r t j).p) ∧
      ∀ T ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ j : Fin (G^2),
        (∀ (C : Type) [Fintype C] (f : C → Alphabet d), Function.Injective f →
        let u := restrictTo d (q G j) f
        let s : Alphabet d → ℝ := factors (scaledMass d) (reserveDepth d p₀ G)
        let I := Fin (Fintype.card C)
        ∀ M : Matrix I C (𝓞 E), Function.Bijective M.mulVec →
          boundedEntries M (Real.exp ((G:ℝ)^4)) →
          ∀ h : I → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
          (prefixMean G fun l => increment u sys pr l M h -
            ∑ i, h i * (fee u pr l + gamma M (s ∘ f) (· < ·) i -
              discount212 d.mesh (Fintype.card L) (marks242 d ∘ f) M i)) ≤ ε) ∧
        ∀ S : Finset (Alphabet d), S.Nonempty →
          shiftAt1632 d sys p₀ pr (q G j) T ε S

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spectral720
