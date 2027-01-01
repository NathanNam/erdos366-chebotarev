import SK1496Assembly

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    (Q : Offers1493 d pr cap G)

open Asymptotics
variable (T : ∀ G, Offers1493 d pr cap G) {H : ℝ} {W R e : ℕ → ℝ}

theorem testsFromPaths1496 (hi : Imaginary E) (hframe : frame1492 sys) (hp : 0 < cap) (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C)
    (hH : 0 < H) (hg : ∀ᶠ G in atTop, 0 ≤ W G ∧ 0 ≤ R G)
    (hd : ∀ᶠ G in atTop, ends1493 d sys p₀ pr cap (T G) H (W G) (R G) (e G))
    (hf : ∀ᶠ G in atTop, fit1495 d sys p₀ pr cap lab C D m s k (T G))
    (he : Tendsto (fun g => e g / (g:ℝ)) atTop (𝓝 0))
    (a : ℕ) (hr : R =O[atTop] (fun g => (Real.log g)^a))
    (hw : W =O[atTop] (fun g => (g:ℝ)^100))
    (lower : ∀ t : ∀ G : ℕ, List (Move1493 d G cap), (∀ G, 0 < G → (t G).length < G) →
      candidateUpper d sys p₀ pr cap (fun G j => XZ d (T G (t G) j).p) →
      candidateLoss d sys p₀ pr cap (fun G j => XZ d (T G (t G) j).p))
    (aux : ∀ q : ∀ G, Plan d G,
      (∀ G, 0 < G → ∃ (u : List (Move1493 d G cap)) (j : Fin (G^2)),
        u.length < G ∧ q G = (T G u j).p) → common d sys pr q)
    (hs : splitSequence E pr p₀) :
    ∃ q : ∀ G, Plan d G, common d sys pr q ∧
      (∀ᶠ G in atTop, groupedAt175 d (q G) sys) ∧
      ∀ (rows : Matrix (Padded d) (Coord n S) (𝓞 E)), rowConditions d rows →
      ∀ (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
        (yo : Coord n S ≃ Fin (Fintype.card (Coord n S))),
        tests d rows xo yo sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G)) := by
  obtain ⟨q,hq,hsame,hu⟩ := selection1495 d sys p₀ pr cap lab C D m s k T hi hframe hp repr hc
    hH hg hd hf he a hr hw lower aux
  exact ⟨q,hq,hsame,fun rows hrow xo yo =>
    bothTests1496 d rows hrow xo yo sys p₀ pr cap hp q hs hu⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.testsFromPaths1496
