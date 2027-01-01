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

omit [Finite D] [Nonempty D] in
theorem relabel {δ : Type} {Y Y' : δ → Type} (e : ∀ r, Y r ≃ Y' r)
    {q : ∀ r, D → Y r} (h : Uniform (fun x r => e r (q r x))) :
    Uniform (fun x r => q r x) := by
  obtain ⟨N,hN,hn⟩ := h
  refine ⟨N,hN,fun y => ?_⟩
  have hy := hn (fun r => e r (y r))
  have he : ∀ x, ((fun r => q r x) = y) =
      ((fun r => e r (q r x)) = fun r => e r (y r)) := by
    intro x
    simp [funext_iff]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun x => (iff_of_eq (he x)))).trans hy

variable {p₀ : Nat.Primes} (G : Fontaine.Branch p₀ E)
local notation "A" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)
local notation "F" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)

theorem completed_projection (hj : j ≤ (Tile.place G).e * L)
    (u : A) (hu : Valued.v (algebraMap A F u) = WithZero.exp (-1 : ℤ))
    (x : ModO E (p₀.val ^ L)) :
    (localEquiv (Tile.place G) u hu j).toEquiv (project G hj x) = localProject G hj u hu x :=
  rfl

end
end Erdos366.Product
