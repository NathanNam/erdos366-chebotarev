import T68Depth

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

theorem pair_power {R : Type} [CommRing R] (a t : R) (j : ℕ) :
    (Ideal.span ({a,t} : Set R))^j ≤ Ideal.span ({a,t^j} : Set R) := by
  induction j with
  | zero =>
    intro x _
    exact Ideal.mem_span_pair.mpr ⟨0,x,by simp⟩
  | succ j ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr ?_
    intro x hx y hy
    obtain ⟨b,c,hx'⟩ := Ideal.mem_span_pair.mp (ih hx)
    obtain ⟨d,e,hy'⟩ := Ideal.mem_span_pair.mp hy
    refine Ideal.mem_span_pair.mpr ⟨b*y+c*t^j*d,c*e,?_⟩
    rw [← hx',← hy',pow_succ]
    ring

variable [IsGalois ℚ E]
variable {q : Nat.Primes} (G : Fontaine.Branch q E) {z : Tilt q}

/-- An element in the place ideal maps into the pair of generators on
the entire tensor ring. There is no projection to a selected component. -/
theorem map_prime (hr : ‖(actual 0 G).e (cutoff q ((prism q).R E) z)‖ = radius G) :
    Ideal.map (rightO (E := E) q) (place G).asIdeal ≤ Ideal.span
      ({cutoff q ((prism q).R E) z,slotXi (prism q) 0 G} : Set ((prism q).R E)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨b,hb,d,hd,he⟩ := cut_lift (actual 0 G) (rightO q a)
  have h := (radius_iff G a).mpr ha
  rw [← hr,← evaluated,← he] at h
  obtain ⟨c,hc⟩ := cut_dvd (actual 0 G) hb (bracket_mem q z) h
  rw [Ideal.mem_comap,Ideal.mem_span_pair]
  refine ⟨c,d,?_⟩
  rw [hd,hc,add_comm,mul_comm d,mul_comm c]
  rfl

theorem integer_in_pair (hr : ‖(actual 0 G).e (cutoff q ((prism q).R E) z)‖ = radius G)
    (a : 𝓞 E) (ha : a ∈ (place G).asIdeal ^ j) :
    rightO q a ∈ Ideal.span ({cutoff q ((prism q).R E) z,monomial q G j} :
      Set ((prism q).R E)) := by
  have hm := Ideal.mem_map_of_mem (rightO q) ha
  rw [Ideal.map_pow] at hm
  exact pair_power _ _ _ (Ideal.pow_right_mono (map_prime G hr) j hm)

end
end Erdos366.Tile
