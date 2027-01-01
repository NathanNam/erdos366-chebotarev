import SK1497Assets
import SK1497Schedule
import SK1496End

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
variable {J : ℕ → ℝ} (T : ∀ G, Schedule1497 d p₀ cap G (J G)) {W R e : ℕ → ℝ}

theorem testsFromWords1497 (hi : Imaginary E) (hframe : frame1492 sys) (hp : 0 < cap) (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C)
    (hJ : Tendsto (fun g => J g / (g:ℝ)^100) atTop (𝓝 1)) (hg : ∀ᶠ G in atTop, 0 ≤ W G ∧ 0 ≤ R G)
    (hd : ∀ᶠ G in atTop, terminal1497 d sys p₀ pr cap (T G) (W G) (R G) (e G))
    (hf : ∀ᶠ G in atTop, stepBills1497 d sys p₀ pr cap lab C D m s k (T G))
    (he : Tendsto (fun g => e g / (g:ℝ)) atTop (𝓝 0))
    (a : ℕ) (hr : R =O[atTop] (fun g => (Real.log g)^a))
    (hw : W =O[atTop] (fun g => (g:ℝ)^100))
    (lower : ∀ t : ∀ G : ℕ, List (Move1493 d G cap), (∀ G, 0 < G → (t G).length < G) →
      candidateUpper d sys p₀ pr cap (fun G j => XZ d (T G (t G) j).p) →
      candidateLoss d sys p₀ pr cap (fun G j => XZ d (T G (t G) j).p))
    (aux : ∀ q : ∀ G, Plan d G,
      (∀ G, 0 < G → ∃ (u : List (Move1493 d G cap)) (j : Fin (G^2)),
        u.length < G ∧ q G = (T G u j).p) → pieces1497 d sys pr q)
    (hs : splitSequence E pr p₀) :
    ∃ q : ∀ G, Plan d G, common d sys pr q ∧
      (∀ᶠ G in atTop, groupedAt175 d (q G) sys) ∧
      ∀ (rows : Matrix (Padded d) (Coord n S) (𝓞 E)), rowConditions d rows →
      ∀ (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
        (yo : Coord n S ≃ Fin (Fintype.card (Coord n S))),
        tests d rows xo yo sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G)) := by
  refine testsFromPaths1496 d sys p₀ pr cap lab C D m s k
    (fun G => offers1497 d p₀ pr cap (T G)) hi hframe hp repr hc hp hg ?_ ?_
    he a hr hw lower ?_ hs
  · filter_upwards [hd,eventually_gt_atTop 0] with G hb hG
    exact endpoints1497 d sys p₀ pr cap (T G) hG hp hb
  · filter_upwards [hf] with G h
    exact installations1497 d sys p₀ pr cap lab C D m s k (T G) h
  · intro q h
    apply assets1497 d sys p₀ pr cap J q hp hs hJ _ (aux q h)
    filter_upwards [eventually_gt_atTop 0] with G hg
    obtain ⟨t,j,_,hj⟩ := h G hg
    exact ⟨t,T G t j,hj⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.testsFromWords1497
