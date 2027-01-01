import N64Frame
import N64Law

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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


open Erdos366.Jets Erdos366.Action Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}


/-- Spectral 6515–6534. Length l + 1 and energy ν(u), with the actual
coefficient map, product of masters, width and choice of floor.
The module U can have any finite generating family. -/
theorem lemma_6_4 (I : Sector)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m)) (hu : u ≠ 0)
    {r : Type} [Fintype r]
    (U : Submodule (L62.Trunc v.resPrime u (l+1)) (r → L62.Trunc v.resPrime u (l+1)))
    (hU : U.FG) (a₀ : Plane) :
    FromColumns (checked_model B I hx hu) hU a₀ :=
  from_columns _ hU a₀

end
end Erdos366.Drop
