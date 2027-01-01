import AA19End
import U18ScalarContact

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
/-- The pieces of an order profile are disjoint for each automorphism.
Different automorphisms may be active on the same frequencies. -/
def Pieces : Prop := ∀ i j, g i = g j → ∀ t, t ∈ A.active i → t ∈ A.active j → i = j

def ones (E : Type) [Field E] (β : Type) (_ : β) (_ : Fin 1) : 𝓞 E := 1

omit [IsGalois ℚ E] in
theorem free_ones (h : Pieces A g) : Free A (tag (v := v) e g) (ones E β) := by
  intro t _ w
  let S := {i // t ∈ A.active i ∧ tag (v := v) e g i = w}
  have : Subsingleton S := by
    constructor
    intro i j
    refine Subtype.ext (h i.val j.val ?_ t i.property.1 j.property.1)
    ext z
    exact e.injective (DFunLike.congr_fun (i.property.2.trans j.property.2.symm) z)
  rcases isEmpty_or_nonempty S with he|hi
  · exact linearIndependent_empty_type
  · obtain ⟨i⟩ := hi
    refine LinearIndependent.of_subsingleton i ?_
    intro h0
    have hm := congrFun h0 0
    simp [ones] at hm

omit [IsGalois ℚ E] [NumberField E] in
theorem trivial_flag (p' : Nat.Primes) (E : Type) [Field E] :
    Transport.OverBase ((LinearEquiv.refl _ _ : Coordinates p' E 1).symm) := by
  refine ⟨fun _ _ => 1,fun x i => ?_⟩
  simp [Subsingleton.elim i (0:Fin 1)]

variable [Fintype β]

/-- The unordered contact integral, using the actual phase-shifted pairs. -/
def contacts (h : Pieces A g) :=
  ∫ u in Cells.base v.resPrime, Embedding.contactSum
    (data A (tag (v := v) e g) q (ones E β) (free_ones A e g h)) u / u^2

theorem pair_cost (h : Pieces A g) :
    (∫ u in Cells.base v.resPrime, Transport.cost
      (data A (tag (v := v) e g) q (ones E β) (free_ones A e g h))
        (LinearEquiv.refl _ _) 0 u / u^2) = contacts A e g q h := by
  unfold contacts
  exact setIntegral_congr_fun (measurableSet_Ico) (fun u _ => congrArg (fun z : ℝ => z/u^2)
    (Embedding.point_contact _ (fun _ _ => by simp [data,ones]) u))

end
end Erdos366.Scalar
