import H68Source

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

/-- A family keeps the lift fixed. The first real input is the floor as
measured from the chosen origin. The second is the height *above* it. -/
abbrev Family (Z : ScaledModel v κ) (I : Sector) (D : Type) [Finite D] [Nonempty D] :=
  ℝ → ℝ → Read Z.series (fun _ => Env.atom I D)

/-- One enlarged request in Spectral 7467–7474. This specifies the
arithmetic data, never a cost bound, saturation or interpolation. -/
inductive Entry (Z : ScaledModel v κ) (I : Sector) (D : Type) [Finite D] [Nonempty D] (T : ℝ) :
    (Y : Type) → (D → Y) → Family Z I D → Prop where
  | tap {Y : Type} [Finite Y] [Nonempty Y] (q : D → Y) :
      Entry Z I D T Y q (fun a t => Read.tap (up (t+a)) (fun _ => q))
  | jet {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
      (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
      {J n L m j : ℕ} {b : Set ℝ}
      (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L) (hm : L < m)
      (hj : j ≤ J) (hb : IsBand b)
      (hi : SimpleBand ((p:ℝ)^(Tile.place (branchOf (v := v) ι σ)).f) b)
      (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ,
        ((p:ℝ)^(Tile.place (branchOf (v := v) ι σ)).f)^i*z ∈ b)
      (he : ∀ᵐ z ∂logHaar, z ∈ b → z*T ≤ top v.resPrime n L m)
      (q : D → Alphabet (branchOf (v := v) ι σ) j)
      (w : Z.ι → D → ModO E (p^L))
      (hw : ∀ i x, project (branchOf (v := v) ι σ)
        (in_range _ (by omega : j ≤ L)) (w i x) = q x) :
      Entry Z I D T (Alphabet (branchOf (v := v) ι σ) j) q
        (fun a t => (arithmetic Z I ι σ a j L m (rise 0 t b)).read w)

theorem rect_data {t : ℝ} (ht : 0 ≤ t) (hb : IsBand b) :
    Window 0 (rise 0 t b) ∧
    (∀ᵐ z ∂logHaar, z ∉ b → rise 0 t b z = 0) ∧
    (∀ᵐ z ∂logHaar, z ∈ b → rise 0 t b z = t) :=
  ⟨hb.window_rise _ _,Eventually.of_forall fun _ h => rise_of_notMem _ _ h,
    Eventually.of_forall fun _ h => (rise_of_mem _ _ h).trans (max_eq_right ht)⟩

theorem rect_ok {t X : ℝ} (ht : 0 ≤ t) (hb : IsBand b)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z*t ≤ X) :
    Admissible b X (rise 0 t b) := by
  obtain ⟨hf,hs,hc⟩ := rect_data ht hb
  refine ⟨hf,hs,?_⟩
  filter_upwards [hc,he] with z h g hz
  rw [h hz]
  exact g hz

end
end Erdos366.Product
