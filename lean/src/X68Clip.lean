import W68Source

namespace Erdos366.Scale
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

def trim (t : ℝ) (h : ℝ → ℝ) (x : ℝ) := max 0 (h x - t / x)

theorem trim_le (hf : Window 0 f) (hr : 0 ≤ r) (hx : 0 < X) : trim r f X ≤ f X :=
  max_le (hf.le hx) (sub_le_self _ (div_nonneg hr hx.le))

theorem trim_admissible (hf : Admissible b X f) (hr : 0 ≤ r) : Admissible b X (trim r f) := by
  refine ⟨hf.1.tilt hr,?_,?_⟩
  · filter_upwards [hf.2.1,logHaar_ae_pos] with x h hx
    intro hs
    exact le_antisymm ((trim_le hf.1 hr hx).trans_eq (h hs)) (le_max_left _ _)
  · filter_upwards [hf.2.2,logHaar_ae_pos] with x h hx
    exact fun hs => (mul_le_mul_of_nonneg_left (trim_le hf.1 hr hx) hx.le).trans (h hs)

theorem trim_ae (he : f =ᵐ[logHaar] g) (t : ℝ) : trim t f =ᵐ[logHaar] trim t g := by
  filter_upwards [he] with x h
  simp only [trim,h]

omit [NumberField E] in
theorem cut_pow (q : Nat.Primes) (z : Tilt q) (d : ℕ) :
    cutoff q ((prism q).R E) (z^d) = (cutoff q ((prism q).R E) z)^d := by
  have ht := bracket_reduction q _ ((prism q).T.pow_mem (bracket_mem q z) d)
  rw [map_pow,reduction_bracket] at ht
  unfold cutoff
  rw [ht,map_pow]

end
end Erdos366.Scale
