import SK187Finite
import SK187Simplex
import SK187Mix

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (q : ∀ G : ℕ, Fin (G^2) → Readings E (Alphabet d) G)

/-- A finite tolerance test at one G and one candidate. -/
def good187 (j : Fin (G^2)) (ε : ℝ) : Prop :=
  ∀ M : Rows d, Function.Bijective M.mulVec →
    boundedEntries M (Real.exp ((G:ℝ)^2)) →
    ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
      |discrepancy d (q G j) sys p₀ pr M h| ≤ ε

theorem goodMono187 (j : Fin (G^2)) : Monotone (good187 d sys p₀ pr cap q j) := by
  intro a b hab ha M hi hm h ht hh
  exact (ha M hi hm h ht hh).trans hab

/-- No extremizing matrix needs to be selected or bounded separately.
The signed average is applied once at the chosen interior depth. -/
theorem feasible187 (hc : 0 < cap) (hu : candidateUpper d sys p₀ pr cap q)
    (hl : candidateLoss d sys p₀ pr cap q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∃ j : Fin (G^2), good187 d sys p₀ pr cap q j ε := by
  obtain ⟨h,s,hp,hs,ha,hh,hv⟩ := simplex187 (Count d) cap hc
  have ht : 0 < s*ε/2 := by positivity
  filter_upwards [eventually_gt_atTop 0,hu _ ht,hl h ha hh _ ht] with G hg hU hL
  let : Nonempty (Fin (G^2)) := ⟨⟨0,pow_pos hg _⟩⟩
  let P := fun M : Rows d => Function.Bijective M.mulVec ∧ boundedEntries M (Real.exp ((G:ℝ)^2))
  let f := fun (i : Fin (G^2)) (M : Rows d) => discrepancy d (q G i) sys p₀ pr M h
  obtain ⟨j,hj⟩ := average187 P f (ε := s*ε/2) (fun M hM => by
    simpa only [Fintype.card_fin,Nat.cast_pow] using hL M hM)
  refine ⟨j,fun M hM hb v hanti hbox => ?_⟩
  obtain ⟨u,ha',hh',heq⟩ := hv v hbox
  have hm := mix187 d (q G j) sys p₀ pr M u v s ⟨hp.le,hs.le⟩
  rw [← heq] at hm
  exact lift187 hp hs he (hj M ⟨hM,hb⟩) (hU j M hM hb u ha' hh')
    (hU j M hM hb v hanti hbox) hm

/-- Fix the candidate before the tolerance, matrices and depth vectors. -/
theorem chosen187 (hc : 0 < cap) (hu : candidateUpper d sys p₀ pr cap q)
    (hl : candidateLoss d sys p₀ pr cap q) :
    ∃ f : ∀ G : ℕ, 0 < G → Fin (G^2), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ G : ℕ in atTop, ∀ hG : 0 < G, good187 d sys p₀ pr cap q (f G hG) ε := by
  have pick (G : ℕ) (hg : 0 < G) :
      ∃ i : Fin (G^2), ∀ ε, (∃ j, good187 d sys p₀ pr cap q (G := G) j ε) →
        good187 d sys p₀ pr cap q i ε := by
    let : Nonempty (Fin (G^2)) := ⟨⟨0,pow_pos hg _⟩⟩
    exact chooseOnce187 _ (goodMono187 d sys p₀ pr cap q)
  choose f hf using pick
  refine ⟨f,fun ε he => ?_⟩
  filter_upwards [feasible187 d sys p₀ pr cap q hc hu hl he] with G hj
  exact fun hg => hf G hg ε hj

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.good187
#print axioms Erdos366.Skeleton.Neutral.goodMono187
#print axioms Erdos366.Skeleton.Neutral.feasible187
#print axioms Erdos366.Skeleton.Neutral.chosen187
