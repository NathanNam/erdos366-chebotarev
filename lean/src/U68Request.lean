import U68Entry
import S14Source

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

/-- The original requests on a tile already placed inside a full simple
band and a common admissible rectangle. The scalar output is the sum of
the layer integrals, before multiplying by the sector mass. -/
inductive Request (Z : ScaledModel v κ) (I : Sector) (D : Type) [Finite D] [Nonempty D] (T : ℝ) :
    (Y : Type) → (D → Y) → (ℝ → Read Z.series (fun _ => Env.atom I D)) → ℝ → Prop where
  | tap {Y : Type} [Finite Y] [Nonempty Y] (q : D → Y) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ T) :
      Request Z I D T Y q (fun a => Read.tap (up (s+a)) (fun _ => q))
        (s * Real.log (Nat.card Y))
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
        (in_range _ (by omega : j ≤ L)) (w i x) = q x)
      {β : Type} (S : Finset β) (o : β → ℕ) (F : β → ℝ → ℝ)
      (ho : ∀ r ∈ S, o r ≤ j) (hf : ∀ r ∈ S, Window 0 (F r))
      (hs : ∀ r ∈ S, ∀ᵐ z ∂logHaar, z ∉ b → F r z = 0)
      (hd : ∀ r ∈ S, ∀ᵐ z ∂logHaar, z ∈ b → F r z ≤ T) :
      Request Z I D T (Alphabet (branchOf (v := v) ι σ) j) q
        (fun a => S.sup fun r => (arithmetic Z I ι σ a (o r) L m (F r)).read w)
        (∑ k ∈ Finset.range j, ∫ z, high (S.filter fun r => k < o r) F z ∂logHaar)

end
end Erdos366.Product
