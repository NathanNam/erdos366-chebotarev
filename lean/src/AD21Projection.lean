import AC21Actual

namespace Erdos366.Depth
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

variable {ι : Type} {u : Ultrafilter ι} {S : Series u}
  {X Y : Type} [Finite X] [Finite Y] [AddCommGroup X] [AddCommGroup Y]
  (b₀ t₀ : Plane) (π : X →+ Y) (J : Probe S I (fun _ => Y))

/-- Dropping unused coordinates from a full tap leaves the same overlap
with an observation on the retained coordinates. -/
theorem project_meet (hr : Function.Surjective π) (hf : Probe.tap b₀ ≤ J)
    (ht : ∀ z ∈ I, temp z b₀ ≤ temp z t₀) :
    J.pull b₀ (fun _ => π) ⊓ Probe.tap t₀ = (J ⊓ Probe.tap t₀).pull b₀ (fun _ => π) := by
  have vanish : ∀ x, π (π.ker.subtype x) = 0 := fun x => x.property
  have kill : (J.pull b₀ (fun _ => π)).pull b₀ (fun _ => π.ker.subtype) ≤ Probe.tap b₀ := by
    refine Probe.le_iff.mpr fun _ x hx => World.has_pull.mpr ⟨hx,World.has_pull.mpr
      ⟨hx.post_tap (fun _ => π.ker.subtype),?_⟩⟩
    exact World.has_zero.congr (Eventually.of_forall fun i => funext fun w => (vanish (x i w)).symm)
  have hk : J.pull b₀ (fun _ => π) ⊓ Probe.tap t₀ ≤ Prefix.known S I b₀ t₀ π :=
    Prefix.prefix_of_killed (f := π.ker.subtype) ht hr
      (fun y hy => ⟨⟨y,hy⟩,rfl⟩) vanish inf_le_right
      ((Probe.pull_mono _ inf_le_left).trans kill)
  rw [← Prefix.meet_surj b₀ π hr hf (Probe.tap_mono ht)]
  exact le_antisymm (le_inf inf_le_left hk) (inf_le_inf_left _ (Prefix.below _ ht))

variable {α : Type} (x : Fin m → α)

def select (R : Type) [AddCommGroup R] : (α → R) →+ (Fin m → R) where
  toFun y j := y (x j)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem select_onto (R : Type) [AddCommGroup R] (hx : Function.Injective x) :
    Function.Surjective (select x R) := fun y =>
  ⟨Function.extend x y 0,funext (hx.extend_apply y 0)⟩

end
end Erdos366.Depth
