import CostOrbit

/-! At the prime 3 the projective loss is half a unit of valuation
precisely on the branch reducing to U³ = 1. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Nat.Primes} {U ζ A : ℂ_[p]} {m : ℝ}

private theorem orbit_close (hp : p.val=3) (hA : VExact p.val A m)
    (hu : FullPoly A U = 0) (hU : VBound p.val U 0) :
    VExact p.val (U^3-1) 0 ∨ VExact p.val (U^3-1) m := by
  have hU3 : VBound p.val (U^3) 0 := by simpa using hU.pow 3
  have h0 : U^3-1 ≠ 0 := by
    intro h
    have e := sub_eq_zero.mp h
    unfold FullPoly at hu
    rw [show U^6=(U^3)^2 by ring,show U^18=(U^3)^6 by ring,e] at hu
    exact hA.ne (by simpa using hu)
  obtain ⟨q,hq⟩ := VExact.exists (p:=p.val) h0
  have hq0 := hq.bound_iff.mp (hU3.sub VExact.one.bound)
  rcases hq0.eq_or_lt with e|h
  · exact Or.inl (e.symm ▸ hq)
  right
  have h3 : VExact p.val (U^3) 0 := by
    simpa using (VExact.one (p:=p.val) (K:=ℂ_[p])).add_of_lt hq.bound h
  have hp1 : VExact p.val (U^3+1) 0 := by
    have hh := (TernaryChart93.two hp).add_of_lt hq.bound h
    rw [show 2+(U^3-1)=U^3+1 by ring] at hh
    exact hh
  have h6 : VExact p.val (U^6) 0 := by rw [show U^6=(U^3)^2 by ring]; simpa using h3.pow 2
  have h18 : VExact p.val (U^18) 0 := by rw [show U^18=(U^3)^6 by ring]; simpa using h3.pow 6
  have h9 : VExact p.val (9:ℂ_[p]) 2 := by
    rw [show (9:ℂ_[p])=3^2 by norm_num]
    simpa using (TernaryChart93.three hp).pow 2
  have h64 : VExact p.val (64:ℂ_[p]) 0 := by
    rw [show (64:ℂ_[p])=2^6 by norm_num]
    simpa using (TernaryChart93.two hp).pow 6
  have hleft := (hq.mul hp1).mul ((h6.sub_of_lt h9.bound (by norm_num)).pow 3)
  have hright := (h64.mul hA).mul h18
  rw [show (U^3-1)*(U^3+1)=U^6-1 by ring,sub_eq_zero.mp hu] at hleft
  have he : q=m := by simpa using hleft.unique hright
  exact he ▸ hq

private theorem orbit_half (hp : p.val=3) (hm : 3 ≤ m)
    (hU : VBound p.val U 0) (h : VExact p.val (U^3-1) m) :
    VBound p.val (1-U) (1/2) := by
  have hn : 1-U ≠ 0 := by
    intro h1
    exact h.ne (by rw [← sub_eq_zero.mp h1]; norm_num)
  obtain ⟨q,hq⟩ := VExact.exists (p:=p.val) hn
  apply hq.bound_iff.mpr
  by_contra! ht
  have hs : VBound p.val ((1-U)^3) (1+q) := by
    rw [show (1-U)^3 = -(U^3-1) - 3*U*(1-U) by ring]
    exact (h.neg.bound.mono (by linarith)).sub
      (by simpa using ((TernaryChart93.three hp).bound.mul hU).mul hq.bound)
  have hh := (hq.pow 3).bound_iff.mp hs
  push_cast at hh
  linarith

private theorem orbit_max (hp : p.val=3) (hz : ζ^2+ζ+1=0) (U : ℂ_[p]) :
    max ‖1-U‖ ‖ζ-ζ^2*U‖ = max ‖1-U‖ ((p.val:ℝ)^(-(1/2:ℝ))) := by
  have h := TernaryChart93.rho hp hz
  have hz1 : ‖ζ‖ = 1 := by simpa [VExact] using zetaUnit hz
  rw [← h]
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    rw [show ζ-ζ^2*U = ζ^2*(1-U)+(ζ-ζ^2) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [norm_mul,norm_pow,hz1])
  · refine max_le (le_max_left _ _) ?_
    rw [show ζ-ζ^2 = -(ζ^2*(1-U))+(ζ-ζ^2*U) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [norm_mul,norm_pow,hz1])

theorem cost_three_local (hp : p.val=3) (hm : 3 ≤ m)
    (hA : VExact p.val A m) (hz : ζ^2+ζ+1=0)
    (hu : FullPoly A U = 0) (hU : VBound p.val U 0) :
    2*m*log (max ‖1-U‖ ‖ζ-ζ^2*U‖) = log ‖U^3-1‖ := by
  rw [orbit_max hp hz]
  rcases orbit_close hp hA hu hU with h|h
  · have he := TernaryChart93.unitDenom rfl hU h
    have hle : (p.val:ℝ)^(-(1/2:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.prop.one_le) (by norm_num)
    rw [he,h,neg_zero,Real.rpow_zero,max_eq_left hle,log_one,mul_zero]
  · have hle := orbit_half hp hm hU h
    have hpos : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    rw [max_eq_right hle,h,log_rpow hpos,log_rpow hpos]
    ring

end
end Global366
#print axioms Global366.cost_three_local
