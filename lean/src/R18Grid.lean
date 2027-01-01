import Q18Source
import R68Ceiling
namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Layer Erdos366.Cyclic Erdos366.Columns
open OAI.NumberTheory.Beal.Jets

abbrev Tap (p : Nat.Primes) := {z : Tilt p // z ≠ 0}

def energy (p : Nat.Primes) (a : Tap p) := nu p a.val

theorem energy_dense (p : Nat.Primes) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ z, a < energy p z ∧ energy p z < b := by
  obtain ⟨w,hw,hp,_⟩ := Erdos366.Rho.top_value p (L:=1) (m:=2) (n:=1) le_rfl
  obtain ⟨z,hz,hs,k,hk⟩ := grid_root hw (show 0 < (b-a)/2 by linarith)
  have h : 0 < nu p z := by
    by_contra! he
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) he
    linarith
  let n := ⌊a / nu p z⌋₊
  have lo : a < ((n:ℝ)+1) * nu p z :=
    (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)
  have hi : (n:ℝ) * nu p z ≤ a :=
    (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg ha.le h.le))
  refine ⟨⟨z^(n+1),pow_ne_zero _ hz⟩,?_⟩
  change a < nu p (z^(n+1)) ∧ nu p (z^(n+1)) < b
  rw [grid_power,Nat.cast_add,Nat.cast_one]
  exact ⟨lo, by rw [add_mul,one_mul]; linarith⟩

theorem untilt_nz (p : Nat.Primes) (a : Tap p) : (a.val.untilt : ℂ_[p]) ≠ 0 :=
  fun h => bracket_ne_zero p a.property ((prism p).T_zero_of (bracket_mem p a.val)
    ((theta_bracket p a.val).trans h))

theorem energy_add (p : Nat.Primes) (a b : Tap p) :
    energy p ⟨a.val*b.val,mul_ne_zero a.property b.property⟩ = energy p a + energy p b := by
  have h : ((a.val*b.val).untilt : ℂ_[p]) = (a.val.untilt : ℂ_[p]) * (b.val.untilt : ℂ_[p]) :=
    congrArg Subtype.val (map_mul PreTilt.untilt a.val b.val)
  simp only [energy,nu,h,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (untilt_nz p a))
    (norm_ne_zero_iff.mpr (untilt_nz p b)),neg_add]
end
end Erdos366.Flag
