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
  (cap : ℝ) (T : Type) [Fintype T]
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem upperBlank1599 (q : ∀ G : ℕ, Fin (G^2) → Plan (blank1593 d T) G)
    (hc : 0 < cap) (hu : candidateUpper1529 (blank1593 d T) sys p₀ pr cap
      (fun G j => XZ (blank1593 d T) (q G j))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ j : Fin (G^2),
    let u := restrictTo (blank1593 d T) (q G j) (spare1595 d T)
    let s : Alphabet d → ℝ := factors (scaledMass d) (reserveDepth d p₀ G)
    let I := Fin (Fintype.card (Alphabet d ⊕ T))
    ∀ M : Matrix I (Alphabet d ⊕ T) (𝓞 E), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^4)) →
      ∀ h : I → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
      (prefixMean G fun l => increment u sys pr l M h -
        ∑ i, h i * (fee u pr l + gamma M (Sum.elim s (fun _ => 1)) (· < ·) i -
          discount212 d.mesh (Fintype.card L) (Sum.elim (marks242 d) (fun _ => 0)) M i)) ≤ ε := by
  intro ε he
  filter_upwards [hu ε he] with G hU j u s I M hm hb h ha hh
  have pos : 1 ≤ Real.exp ((G:ℝ)^4) := Real.one_le_exp (by positivity)
  obtain ⟨N,k,hn,hb',ha',hh',eq⟩ :=
    full1596 (blank1593 d T) (spare1595 d T) (spareInject1595 d T)
      (q G j) sys p₀ pr pos hc.le M hm hb h ha hh
  have hs : (fun c => factors (scaledMass (blank1593 d T))
      (reserveDepth (blank1593 d T) p₀ G) (spare1595 d T c)) =
      Sum.elim s (fun _ : T => (1:ℝ)) := by
    funext c
    cases c with
    | inl a => exact factors1595 d T p₀ G a
    | inr t => exact (blankMarks1595 d T t p₀ G).2
  have hm' : (fun c => marks242 (blank1593 d T) (spare1595 d T c)) =
      Sum.elim (marks242 d) (fun _ : T => 0) := by
    funext c
    cases c with
    | inl a => exact marks1595 d T a
    | inr t => exact (blankMarks1595 d T t p₀ G).1
  rw [hs,hm'] at eq
  exact eq.ge.trans (hU j N hn hb' k ha' hh')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upperBlank1599
