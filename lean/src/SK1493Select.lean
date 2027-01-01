import SK1493Paths
import SK1493Words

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
  (cap : ℝ) (Q : ∀ G, Offers1493 d pr cap G)

omit [IsGalois ℚ E] in
theorem selected1493 {lo hi e : ℕ → ℝ}
    (hc : ∀ᶠ G in atTop, chain1493 d sys p₀ pr cap (Q G) (lo G) (hi G) (e G))
    (ht : Tendsto (fun G => (hi G-lo G)/(G:ℝ) + e G) atTop (𝓝 0)) :
    ∃ s : ∀ G : ℕ, List (Move1493 d G cap), (∀ G, 0 < G → (s G).length < G) ∧
      candidateUpper d sys p₀ pr cap (fun G j => XZ d (Q G (s G) j).p) := by
  let good := fun G => 0 < G ∧ chain1493 d sys p₀ pr cap (Q G) (lo G) (hi G) (e G)
  have pick (G : ℕ) : ∃ s : List (Move1493 d G cap), (0 < G → s.length < G) ∧
      (good G → ∀ j (M : Rows d), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^2)) →
      ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        discrepancy d (XZ d (Q G s j).p) sys p₀ pr M h ≤ (hi G-lo G)/(G:ℝ) + e G) := by
    by_cases hg : good G
    · obtain ⟨s,h,h'⟩ := selectLevel1493 d sys p₀ pr cap (Q G) hg.1 hg.2
      exact ⟨s,fun _ => h, fun _ => h'⟩
    exact ⟨[],fun hp => hp,fun h => (hg h).elim⟩
  choose s hs hq using pick
  refine ⟨s,hs,?_⟩
  intro ε hε
  filter_upwards [hc,eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hε)]
    with G h hp he j M hm hb t ho hr
  exact (hq G ⟨hp,h⟩ j M hm hb t ho hr).trans he.le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.selected1493
