import S14Zoom
import S14Pieces

namespace Erdos366.Sep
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
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

open Erdos366.Rho
variable {α' β' : Type*}

variable {q : ℝ} {F : β' → ℝ → ℝ} {D : Finset β'}

theorem slice_disjoint (hq : 1 < q) (d : ℕ) (hb : SimpleBand (q^d) b)
    (hF : ∀ j ∈ D, Admissible b X (F j)) :
    ∀ᵐ z ∂logHaar, ∀ i j : ℤ, i ≠ j → (d:ℤ) ∣ j-i →
      (∀ y ∈ D, slice q i (F y) z = 0) ∨ (∀ y ∈ D, slice q j (F y) z = 0) := by
  filter_upwards [overlap q hq d b hb D F (fun y hy => (hF y hy).2.1)] with z hz
  intro i j hij hd
  refine (hz i j hij hd).imp ?_ ?_
  · intro h y hy
    simp [slice,Set.indicator,h y hy]
  · intro h y hy
    simp [slice,Set.indicator,h y hy]

theorem total_area (hq : 1 < q) (hb : IsBand b) (hX : 0 ≤ X)
    (hF : ∀ j ∈ D, Admissible b X (F j)) (o : β' → ℕ) (J : ℕ)
    {S : Finset ℤ} (hS : S.Nonempty)
    (hc : ∀ x ∈ b, ∃ i ∈ S, x ∈ Ico (q^i) (q^(i+1 : ℤ))) :
    (∑ i ∈ S, ∑ k ∈ Finset.range J,
      ∫ r, high (D.filter fun j => k < o j) (fun y => slice q i (F y)) r ∂logHaar) =
    ∑ k ∈ Finset.range J, ∫ r, high (D.filter fun j => k < o j) F r ∂logHaar := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [high_slice]
  exact (areas hq hS (high_ok hb hX (fun y hy => hF y (Finset.mem_filter.mp hy).1)) hc).symm

end
end Erdos366.Sep
