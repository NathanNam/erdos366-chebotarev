import M68Profiles
import M68Fragment

namespace Erdos366.Gate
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

variable {I₁ I₂ O : Sector} {C : Cut} {s t : Set ℝ}
  {h : ℝ → ℝ} {a : ℝ} {j₁ j₂ : ℕ}

variable (Z) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
  (a : ℝ)

theorem focused (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (_hj : j₁+j₂ ≤ J) (hL : J+n-1 ≤ L) (hm : L < m)
    (h₁ : I₁ ≤ C.I) (h₂ : I₂ ≤ C.I) (hd : Between I₁ I₂ C.J)
    (hs : IsBand s) (ht : IsBand t) (hb : IsBand b)
    (hf : Admissible s (top v.resPrime n L m) f)
    (hg : Admissible t (top v.resPrime n L m) g)
    (hh : Admissible b (top v.resPrime n L m) h)
    (he : Prices I₁ I₂ C.J b j₁ j₂ f g h)
    (Ω : World Z.series) (x y : Ω.Val (fun _ => ModO E (p^L)))
    (hx : Ω.Has (arithmetic Z I₁ ι σ a j₁ L m f) x)
    (hy : Ω.Has (arithmetic Z I₂ ι σ a j₂ L m g) y) :
    Ω.Has ((arithmetic Z C.J ι σ a (j₁+j₂) L m h).focus C.I (up a)) (x*y) := by
  unfold arithmetic at hx hy ⊢
  rw [base_shift] at hx hy ⊢
  exact shifted C (up a) (base_products Z (branchOf (v := v) ι σ) hκ
    (by omega) hm h₁ h₂ hd hs ht hb hf hg hh he) Ω x y hx hy

/-- The specification includes the focused reading on the raw product,
existence of an output fragment, and the reading on every sufficiently
precise fragment. The guaranteed depth is the actual essential supremum. -/
def Output (C : Cut) (j L m : ℕ) (h : ℝ → ℝ) (Ω : World Z.series)
    (xy : Ω.Val (fun _ => ModO E (p^L))) : Prop :=
  let P := arithmetic Z C.J ι σ a j L m h
  let T := up (essSup (fun r => a + h r) logHaar)
  Ω.Has (P.focus C.I (up a)) xy ∧
    (∃ z : Ω.Val (fun _ => ModO E (p^L)), Ω.Has (Probe.tap (up a) : Probe Z.series C.J _) z ∧
      Ω.Has (Probe.mask C.J (up a) T : Probe Z.series C.I _) (xy-z) ∧ Ω.Has P z) ∧
    (∀ z : Ω.Val (fun _ => ModO E (p^L)), Ω.Typed C.J z →
      Ω.Has (Probe.mask C.J (up a) T : Probe Z.series C.I _) (xy-z) → Ω.Has P z)

end
end Erdos366.Gate
