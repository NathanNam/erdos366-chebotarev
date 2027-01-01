import U68Grouped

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

variable (Z) (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
local notation "G" => branchOf (v := v) ι σ
variable {T : ℝ}

omit [Finite D] [Nonempty D] [IsGalois ℚ E] in
theorem raise_lift {q : D → Alphabet G j} {w : Z.ι → D → ModO E (p^l)}
    {hj : j ≤ (Tile.place G).e * l} (hw : ∀ i x, project G hj (w i x) = q x)
    (hl : l ≤ L) (hJ : j ≤ L) :
    ∃ W : Z.ι → D → ModO E (p^L),
      (∀ i x, project G (in_range G hJ) (W i x) = q x) ∧
      ∀ i x, red Z E hl i (W i x) = w i x := by
  choose y hy using fun i x => modO_surjective (w i x)
  refine ⟨fun i x => modO (p^L) (y i x),?_,?_⟩
  · intro i x
    rw [← hw i x,← hy i x,project_mod,project_mod]
  · intro i x
    exact (lower_mod v.resPrime hl (y i x)).trans (hy i x)

theorem preserve (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ l) (hL : l ≤ L) (hm : l < m) (hM : L < M)
    (hb : IsBand b) (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z*f z ≤ top v.resPrime n l m)
    (hp : top v.resPrime n l m ≤ top v.resPrime n L M)
    {w : Z.ι → D → ModO E (p^l)} {W : Z.ι → D → ModO E (p^L)}
    (hw : ∀ i x, red Z E hL i (W i x) = w i x) :
    ((arithmetic Z I ι σ 0 j l m f).read w : Read Z.series (fun _ => Env.atom I D)) =
      (arithmetic Z I ι σ 0 j L M f).read W := by
  have he' : ∀ᵐ z ∂logHaar, z ∈ b → z*f z ≤ top v.resPrime n L M :=
    he.mono fun _ h hz => (h hz).trans hp
  rw [← compatibility Z I ι σ 0 hκ hJ hn hj hl hL hm hM hb hf hs he he']
  refine Read.ext fun V x hx => ?_
  have hW : V.Has (Probe.tap (up 0) : Probe Z.series I _) (fun i ω => W i (x i ω)) := by
    rw [up_zero,World.has_tap]
    exact ⟨(World.assigns_atom.mp hx).1.map W,(World.assigns_atom.mp hx).2.map W⟩
  rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),World.has_pull,
      and_iff_right hW]
  simp only [hw]

end
end Erdos366.Product
