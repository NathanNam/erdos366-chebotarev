import AF21Profile
import AF21Reindex

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

open Erdos366.Depth
open Erdos366.Primary

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

variable [Fintype β]

def portion (s : Set (ℤ × β)) [Fintype s] (a : Fin m) :=
  let b := fun j : s => pos j.val.2
  pairs (part b (fun j => (j.val.1,tag (v := v) e g j.val.2)) a)
    (part b (fun j => q j.val.2) a)

/-- On a single alignment piece, every occurrence and its order
are preserved. Only the enumeration of the unordered pairs changes. -/
theorem aligned_contacts (h : Separate A g pos) (a : Fin m) (u : ℝ)
    (s : Set (ℤ × β)) [Fintype s] (he : pattern A u = s) :
    Embedding.contactSum (scalar_data A e g q pos h a) u =
      portion e g q pos s a := by
  subst s
  let B := scalar_data A e g q pos h a
  let := (Transport.aligned_finite B u).fintype
  let R := Fintype.equivFin (Transport.aligned B u)
  have hr : Function.Injective (fun j => (R j).val) := Fin.val_injective.comp R.injective
  have heq := reindex_pairs (restrict_slots A e g q pos h a u)
      (part (fun j : pattern A u => pos j.val.2) (fun j => (j.val.1,tag (v := v) e g j.val.2)) a)
      (part (fun j : pattern A u => pos j.val.2) (fun j => q j.val.2) a)
      (Transport.slots B u) (Transport.orders B u) (fun _ => rfl) (fun _ => rfl)
  have hrank := Embedding.unordered_eq (Transport.slots B u) (Transport.orders B u)
    (fun j => (R j).val) hr
  exact hrank.trans heq.symm

theorem one_contact (h : Separate A g pos) (a : Fin m) :
    Scalar.contacts (subprofile A pos a) e (part pos g a) (part pos q a)
        (subpieces A g pos h a) =
      ∑ i : Cell A false Unit, ∫ u in piece monochrome i, portion e g q pos i.val a / u^2 := by
  refine (Cells.integrate A false monochrome measurable_mono
    (fun u => Embedding.contactSum (scalar_data A e g q pos h a) u / u^2)
    (fun i u => portion e g q pos i.val a / u^2) ?_ ?_).2
  · intro i
    exact band_integrable (band_piece measurable_mono i) _ continuous_const
  · intro i u hu
    exact congrArg (· / u^2) (aligned_contacts A e g q pos h a u i.val hu.1.2)

end
end Erdos366.Fibres
