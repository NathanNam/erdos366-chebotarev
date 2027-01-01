import S14AddMaster
import S14AddRaw

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)

variable [IsGalois ℚ E]

/-- Spectral 7425–7435 on a simple base band. The left side uses every
literal jet together. The right side uses the unrestricted frame, and
assesses each slot's full family jointly, including all its orders. -/
theorem readings_split {β : Type*} (B : Frame Z (l+1) m b) (I : Sector) (a : Plane)
    (g : Fontaine.Branch v.resPrime E) (S : Finset ℤ) (T : ℤ → Finset β)
    (o : ℤ → β → ℕ) (f : ℤ → β → ℝ → ℝ) (hi : SimpleBand p b)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      IsCoprime (slotXi (prism v.resPrime) i g) (slotXi (prism v.resPrime) j g))
    (hf : ∀ i ∈ S, ∀ j ∈ T i, Window 0 (f i j))
    (hs : ∀ i ∈ S, ∀ j ∈ T i, ∀ᵐ r ∂logHaar, r ∉ b → f i j r = 0)
    (he : ∀ i ∈ S, ∀ j ∈ T i, ∀ᵐ r ∂logHaar, r ∈ b →
      r * f i j r ≤ ceiling v.resPrime (l+1) m) :
    (stack a S fun i => stack a (T i) fun j =>
      literalJet Z I (l+1) m ((slotXi (prism v.resPrime) i g) ^ o i j) a (f i j)).cap a =
    ∑ i ∈ S, (stack a (T i) fun j =>
      ((unshifted Z E (l+1) m I (f i j)).shift a).transfer
        ((action Z E (l+1) m).act ((slotXi (prism v.resPrime) i g) ^ o i j))
        (Probe.tap a)).cap a := by
  obtain ⟨P,hP⟩ := cover_family Z E B I S T f hf hs he
  exact split_raw (action Z E (l+1) m) a S (fun i => slotXi (prism v.resPrime) i g) T o P
    (fun i j => unshifted Z E (l+1) m I (f i j)) hc (overLit Z E (l+1)) _ hP
    (kept Z E B I hi (ceiling_end _ _ _))

end
end Erdos366.Sep
