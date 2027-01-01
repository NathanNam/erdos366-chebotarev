import ThueReflect

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Replace r/s by an integer representative u modulo M.
The norm identity makes this a root of X²+X+1 modulo M. -/
theorem residue {r s c M : ℤ} (hl : 1<M) (hg : Int.gcd r s=1)
    (hn : r^2+r*s+s^2=c*M) :
    ∃ u : ℤ, 1<u ∧ M ∣ r-u*s ∧ M ∣ u^2+u+1 := by
  obtain ⟨x,y,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
  let v := 2*y-y^2*s-x^2*(r+s)
  have hv : v*s+x^2*c*M=1 := by
    unfold v
    linear_combination -(x^2)*hn+(1+x*r-y*s)*h
  have hs : IsCoprime M s := ⟨x^2*c,v,by linear_combination hv⟩
  let u := r*v%M+M
  have hr : M ∣ r-u*s := by
    refine ⟨r*(x^2*c)+s*((r*v)/M-1),?_⟩
    unfold u
    linear_combination -r*hv - s*(Int.emod_add_mul_ediv (r*v) M)
  refine ⟨u,by unfold u;have := Int.emod_nonneg (r*v) (by omega : M≠0);omega,hr,?_⟩
  apply (show IsCoprime M (s^2) from hs.pow_right).dvd_of_dvd_mul_left
  rw [show s^2*(u^2+u+1)=r^2+r*s+s^2-(r-u*s)*(r+u*s+s) by ring,hn]
  exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left hr _)

end Thue366
#print axioms Thue366.residue
