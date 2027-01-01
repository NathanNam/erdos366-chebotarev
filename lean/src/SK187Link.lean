import SK187Upper
import SK187Plan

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

universe u
theorem hasLevel187 (j : Fin (G^2)) : 0 < G := by
  by_contra! h
  have e := Nat.eq_zero_of_le_zero h
  subst G
  exact Fin.elim0 j

/-- Specialization to the existing small alphabet. Raw extension
identities require one common t for all prefixes, for each M and h.
The predicted and actual changes must use the very same full test. -/
theorem link187 (D : ∀ G : ℕ, Level187.{u} G) {A b : ℕ → ℝ}
    (hA : ∀ᶠ G in atTop, Bound187 (D G) (A G))
    (hb : ∀ᶠ G in atTop, Basal187 (D G) (b G))
    (hA0 : Tendsto (fun G => A G / (G:ℝ)) atTop (𝓝 0))
    (hb0 : Tendsto b atTop (𝓝 0)) {K : ℝ} (hK : 0 < K)
    (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (cap : ℝ)
    (q : ∀ G, Choice187 (D G) → Fin (G^2) → Plan d G)
    (f F : ∀ G k, (D G).T k → ℕ → ℝ)
    (hδ : ∀ G k a l, (D G).δ k a l = f G k a l - F G k a l)
    (he : ∀ᶠ G in atTop, ∀ (s : Choice187 (D G)) (j : Fin (G^2)),
        ∀ M : Rows d, Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^2)) →
        ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        ∃ t : (D G).T (s.1.val+1), (D G).step s.1 s.2 j t ∧
        (∀ l : Fin (G^40), increment (XZ d (q G s j)) sys pr (l.val+1) M h =
          K * (f G _ t (l.val+1) - f G _ ((D G).base s.1 s.2 j) (l.val+1))) ∧
        (∀ l : Fin (G^40), prediction d (XZ d (q G s j)) p₀ pr (l.val+1) M h =
          K * (F G _ t (l.val+1) - F G _ ((D G).base s.1 s.2 j) (l.val+1)))) :
    ∃ s : ∀ G : ℕ, 0 < G → Choice187 (D G),
      candidateUpper d sys p₀ pr cap
        (fun G j => XZ d (q G (s G (hasLevel187 j)) j)) := by
  obtain ⟨s,hs⟩ := allUpper187 D hA hb hA0 hb0 hK
  refine ⟨s,fun ε hε => ?_⟩
  filter_upwards [hs ε hε,he] with G hup he' j M hM hB h hh hi
  obtain ⟨t,ht,hf,hF⟩ := he' (s G (hasLevel187 j)) j M hM hB h hh hi
  exact hup (hasLevel187 j) j t ht (f G _) (F G _) (hδ G _)
    (fun l => increment (XZ d (q G (s G (hasLevel187 j)) j)) sys pr l M h)
    (fun l => prediction d (XZ d (q G (s G (hasLevel187 j)) j)) p₀ pr l M h) hf hF

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hasLevel187
#print axioms Erdos366.Skeleton.Neutral.link187
