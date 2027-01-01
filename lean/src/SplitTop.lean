import SplitCeiling
import CubeResidue

namespace Split366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1300
open Weighted93
variable {n u l : ℕ}

theorem weight_bound (hf : Nat.Full 2 n) (he : n+1=u^3) (hl : u=1+3*l^2) :
    weight (n+1) < 2^792 := by
  have hh := CubeTail366.cube_weight_dvd (Nat.succ_pos n) (x:=u) (d:=1) (by simpa)
  rw [one_pow,mul_one] at hh
  exact (Nat.le_of_dvd (by positivity) hh).trans_lt
    (by rw [show 792=396*2 by decide,pow_mul]
        exact Nat.pow_lt_pow_left (ceiling hf he hl) (by decide))

theorem no_face (hf : Nat.Full 2 n) (he : n+1=u^3) (hi : 2^910 ≤ weight (n+1)) :
    ∀ l : ℕ, u ≠ 1+3*l^2 := by
  intro l hl
  have h := weight_bound hf he hl
  omega

/-- For a pure cube in the high range with 3 dividing n, the factorization
    (u-1)/3 = x²y³ must have a nonsquare cube base y, with 3 dividing neither x nor y. -/
theorem top_factors (hf : Nat.Full 2 n) (he : n+1=u^3) (hi : 2^910 ≤ weight (n+1))
    (h3 : 3 ∣ n) :
    ∃ x y : ℕ, 0<x ∧ 1<y ∧ ¬3 ∣ x ∧ ¬3 ∣ y ∧
      (∀ z : ℕ, y ≠ z^2) ∧ u=1+3*x^2*y^3 := by
  have large := CubeTail366.large_scaled_cube (x:=u) (d:=1) (by simpa) (by decide) hi
  have hu : 1 < u := by
    by_contra! he'
    have t := Nat.pow_le_pow_left he' 3
    rw [one_pow] at t
    omega
  have hg : Nat.Full 3 (n+1) := he.symm ▸ Paired366.power_full u 3
  obtain ⟨_,_,_,hv⟩ := Mixed366.high_data hf hg hi
  obtain ⟨c,x,y,dc,pc,px,py,eq⟩ := Paired366.factors (by decide : 0<3) hu
    (by rwa [show u^3-1=n by omega])
  have du : 3 ∣ u-1 := by
    have hm : u^3%3 = 1 := by omega
    rw [Nat.pow_mod] at hm
    have h : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rcases h with e|e|e <;> rw [e] at hm <;> first | contradiction | omega
  have ne : ¬9 ∣ u-1 := by
    intro bad
    obtain ⟨m,hm⟩ := bad
    have h : u=9*m+1 := by omega
    have d : 3^3 ∣ n := by
      refine ⟨m+9*m^2+27*m^3,?_⟩
      apply Nat.add_right_cancel (m:=1)
      rw [he,h]
      ring
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp d
    omega
  have e : u-1=c*x^2*y^3 := by omega
  have dx : ¬ 3 ∣ x := by
    intro bad
    apply ne
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd bad 2) _) _
  have dy : ¬ 3 ∣ y := by
    intro bad
    apply ne
    rw [e]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd bad 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 3))) _
  rw [e] at du
  have dd := ((Nat.prime_three.dvd_mul.mp du).resolve_right
    (fun h => dy (Nat.prime_three.dvd_of_dvd_pow h)))
  have cc := (Nat.prime_three.dvd_mul.mp dd).resolve_right
    (fun h => dx (Nat.prime_three.dvd_of_dvd_pow h))
  have ec := Nat.dvd_antisymm dc cc
  have ny (z : ℕ) : y ≠ z^2 := by
    intro ez
    apply no_face hf he hi (x*z^3)
    rw [eq,ec,ez]
    ring
  exact ⟨x,y,px,by have := ny 1; norm_num at this; omega,dx,dy,ny,by rw [eq,ec,add_comm]⟩

end
end Split366
#print axioms Split366.weight_bound
#print axioms Split366.no_face
#print axioms Split366.top_factors
