import SK1596End
import SK1529End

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
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ)
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem allSubsets1603 (q : ∀ G : ℕ, Fin (G^2) → Plan d G)
    (hc : 0 < cap) (hu : candidateUpper1529 d sys p₀ pr cap
      (fun G j => XZ d (q G j))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ j : Fin (G^2),
    ∀ (C : Type) [Fintype C] (f : C → Alphabet d), Function.Injective f →
    let u := restrictTo d (q G j) f
    let s : Alphabet d → ℝ := factors (scaledMass d) (reserveDepth d p₀ G)
    let I := Fin (Fintype.card C)
    ∀ M : Matrix I C (𝓞 E), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^4)) →
      ∀ h : I → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
      (prefixMean G fun l => increment u sys pr l M h -
        ∑ i, h i * (fee u pr l + gamma M (s ∘ f) (· < ·) i -
          discount212 d.mesh (Fintype.card L) (marks242 d ∘ f) M i)) ≤ ε := by
  intro ε he
  filter_upwards [hu ε he] with G bound j C _ f hf u s I M hm hb h ha hh
  have pos : 1 ≤ Real.exp ((G:ℝ)^4) := Real.one_le_exp (by positivity)
  obtain ⟨N,k,hn,hb',ha',hh',eq⟩ :=
    full1596 d f hf (q G j) sys p₀ pr pos hc.le M hm hb h ha hh
  exact eq.ge.trans (bound j N hn hb' k ha' hh')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.allSubsets1603
