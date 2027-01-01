import F68Source

namespace Erdos366.Tile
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
open Erdos366.Frob

variable [IsGalois ℚ E]
variable {q : Nat.Primes} (G : Fontaine.Branch q E)

def place : FinPlace E := (PPlace.ofHom q G).val

omit [IsGalois ℚ E] in
theorem place_prime : (place G).resPrime = q := Subtype.ext (PPlace.ofHom q G).property

def rightO (q : Nat.Primes) : 𝓞 E →+* (prism q).R E :=
  (Algebra.TensorProduct.includeRight (R := ℤ)).toRingHom

theorem evaluated (a : 𝓞 E) : (actual 0 G).e (rightO q a) = G a := by
  change slotEv (prism q) 0 G (TensorProduct.tmul ℤ (1 : (prism q).A) a) = _
  rw [slotEv_tmul, map_one, map_one, one_mul]

/-- The absolute value of a local uniformizer is attained by a cutoff at shift zero. -/
theorem attained : ∃ u : Tilt q, u ≠ 0 ∧ nu q u = Real.log q.val / (place G).e ∧
    ‖(actual 0 G).e (cutoff q ((prism q).R E) u)‖ = radius G := by
  obtain ⟨a,ha⟩ := radius_witness G
  obtain ⟨b,hb,_,_,he⟩ := cut_lift (actual 0 G) (rightO q a)
  let u := reduction q b
  have hr : ‖(actual 0 G).e (cutoff q ((prism q).R E) u)‖ = radius G := by
    rw [cutoff,show L62.bracket q u = b from bracket_reduction q b hb,he,evaluated,ha]
  refine ⟨u,?_,?_,hr⟩
  · intro h
    rw [h,cutoff,bracket_zero,map_zero,map_zero,norm_zero] at hr
    exact (radius_pos G).ne hr
  · have e := cut_log 0 G u
    rw [hr,radius_log,zpow_zero,one_mul,neg_div,neg_neg] at e
    exact e.symm

end
end Erdos366.Tile
