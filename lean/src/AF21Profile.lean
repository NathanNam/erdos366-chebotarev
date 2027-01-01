import AF21Cells
import AB20Labels

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

def subprofile {p' : Nat.Primes} (A : Family p' β) (pos : β → Fin m) (a : Fin m) :
    Family p' (Fibre pos a) where
  active j := A.active j.val
  band j := A.band j.val

omit [IsGalois ℚ E] [Fintype β] in
theorem subpieces (h : Separate A g pos) (a : Fin m) :
    Pieces (subprofile A pos a) (part pos g a) := by
  intro i j hg u hi hj
  exact Subtype.ext (h i.val j.val (i.property.trans j.property.symm) hg u hi hj)

def scalar_data (h : Separate A g pos) (a : Fin m) :=
  data (subprofile A pos a) (tag (v := v) e (part pos g a)) (part pos q a)
    (ones E (Fibre pos a)) (free_ones _ e _ (subpieces A g pos h a))

/-- The occurrence (s,j) goes on the scalar input as (s,⟨j,hj⟩).
The inverse forgets only the proof of j's coordinate. -/
def restrict_slots (h : Separate A g pos) (a : Fin m) (u : ℝ) :
    Fibre (fun j : pattern A u => pos j.val.2) a ≃
      Transport.aligned (scalar_data A e g q pos h a) u where
  toFun j := ⟨(j.val.val.1,⟨j.val.val.2,j.property⟩),j.val.property⟩
  invFun j := ⟨⟨(j.val.1,j.val.2.val),j.property⟩,j.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def contact_total (h : Separate A g pos) :=
  ∑ a : Fin m, Scalar.contacts (subprofile A pos a) e (part pos g a) (part pos q a)
    (subpieces A g pos h a)

end
end Erdos366.Fibres
