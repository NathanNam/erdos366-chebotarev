import H68Moving

namespace Erdos366.Raise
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

variable (Z) {D : Z.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {A : ∀ i, Env (D i)} {θ : ℝ}

/-- The input list for Spectral 6805–6808. Each entry gives its two
endpoints and the reading at the interpolated top in the same context.
A jet can be on an entire sector or focused on a subsector. -/
inductive Segment (θ : ℝ) : Read Z.series A → Read Z.series A → Read Z.series A → Prop where
  | jet {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
      (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
      {I S : Sector} (hS : S ≤ I) (c₀ : ℝ) {a x y : ℝ} {L m n j : ℕ} {b : Set ℝ}
      (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
      (hb : IsBand b)
      (hx : Admissible b (top v.resPrime n L m) (rise 0 (x-a) b))
      (hy : Admissible b (top v.resPrime n L m) (rise 0 (y-a) b))
      {w : ∀ i, D i → ModO E (p^L)} (hw : ∀ᶠ i in Z.U, (A i).Typed I (w i)) :
      Segment θ (((arithmetic Z S ι σ a j L m (rise 0 (x-a) b)).focus I (up c₀)).read w)
        (((arithmetic Z S ι σ a j L m (rise 0 (y-a) b)).focus I (up c₀)).read w)
        (((arithmetic Z S ι σ a j L m (rise 0 (mix θ x y-a) b)).focus I (up c₀)).read w)
  | tap {Y : Z.ι → Type} (w : ∀ i, D i → Y i) (x y : ℝ) :
      Segment θ (Read.tap (up x) w) (Read.tap (up y) w) (Read.tap (up (mix θ x y)) w)
  | localTap {Y : Z.ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
      {I S : Sector} (hS : S ≤ I) {w : ∀ i, D i → Y i}
      (hw : ∀ᶠ i in Z.U, (A i).Typed I (w i)) (c₀ x y : ℝ) :
      Segment θ ((Probe.mask (I := I) S (up c₀) (up x)).read w)
        ((Probe.mask (I := I) S (up c₀) (up y)).read w)
        ((Probe.mask (I := I) S (up c₀) (up (mix θ x y))).read w)

variable {Z}
theorem segment_joint {R₀ R₁ Rm : Read Z.series A}
    (hθ : θ ∈ Icc 0 1) (h : Segment Z θ R₀ R₁ Rm) :
    Joint θ R₀ R₁ Rm := by
  cases h with
  | jet ι σ hS c₀ hκ hm hn hL hl hb hx hy hw =>
    exact moving Z _ ι σ hS c₀ hθ hκ hm hn hL hl hb hx hy hw
  | tap w x y => exact extra w x y θ
  | localTap hS hw c₀ x y => exact focused_extra hS hw c₀ x y θ hθ

end
end Erdos366.Raise
