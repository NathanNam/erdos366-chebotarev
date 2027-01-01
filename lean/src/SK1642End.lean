import SK1642Charge
import SK1642Common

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
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 540000
set_option maxRecDepth 17500
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "IdU" => (1 : Matrix U₀ U₀ (𝓞 E))

theorem costs1642 (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (u u₀ : Readings E U₀ G) (hs : u = u₀)
    (l : ℕ) (H b : ℝ) :
    shiftCost187 u sys pr l (H/2) = shiftCost187 u₀ sys pr l (H/2) ∧
    increment (shiftObs187 u (H/2)) sys pr l IdU (fun _ => b) =
      increment (shiftObs187 u₀ (H/2)) sys pr l IdU (fun _ => b) ∧
    ∀ {v : FinPlace E} {κ : ℝ} (W : ScaledModel v κ),
      ((base u pr l + extension u IdU (fun _ => H/2)).read W).cost =
        ((base u₀ pr l + extension u₀ IdU (fun _ => H/2)).read W).cost := by
  exact charge1642 sys pr u u₀ hs l H b

theorem live1642 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (q : ∀ G : ℕ, Fin (G^2) → Plan D₀ G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide D₀ G cap)), t.length < G ∧
        ∀ j, q G j = (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p) :
    ∀ᶠ G : ℕ in atTop, ∀ j₀ : Fin (G^2),
      let u₀ := restrictTo D₀ (q G j₀) (reduced1633 d Y₀)
      ∀ j : Fin (G^2), let u := restrictTo D₀ (q G j) (reduced1633 d Y₀)
      u = u₀ ∧ ∀ (l : ℕ) (H b : ℝ),
        shiftCost187 u sys pr l (H/2) = shiftCost187 u₀ sys pr l (H/2) ∧
        increment (shiftObs187 u (H/2)) sys pr l IdU (fun _ => b) =
          increment (shiftObs187 u₀ (H/2)) sys pr l IdU (fun _ => b) ∧
        ∀ {v : FinPlace E} {κ : ℝ} (W : ScaledModel v κ),
          ((base u pr l + extension u IdU (fun _ => H/2)).read W).cost =
            ((base u₀ pr l + extension u₀ IdU (fun _ => H/2)).read W).cost := by
  filter_upwards [live] with G h j₀ u₀ j u
  obtain ⟨r,t,ht,eq⟩ := h
  have hs : u = u₀ := by
    unfold u u₀
    rw [eq j,eq j₀]
    exact common1642 d sys p₀ pr cap Z C shape current r t ht j₀ j
  exact ⟨hs,costs1642 d sys pr u u₀ hs⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.costs1642
#print axioms Erdos366.Skeleton.Neutral.live1642
