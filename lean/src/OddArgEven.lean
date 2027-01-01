import OddArgSum
namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "EZ" => QuadraticAlgebra ℤ (-1) (-1)
open Finset
open scoped QuadraticAlgebra

theorem slot_basis {R : EZ} (him : R.im=1 ∨ R.im= -1) (z : EZ) :
    ∃ a b : ℤ, z = (a:EZ)+b*R := by
  rcases him with hi|hi
  · refine ⟨z.re-z.im*R.re,z.im,?_⟩
    ext <;> simp [hi]
  · refine ⟨z.re+z.im*R.re,-z.im,?_⟩
    ext <;> simp [hi]

/-- The two base points b=0,−1 are exchanged by the reflected power. -/
theorem slot_reflect {p : ℕ} {k t b : ℤ} (ht : t=1 ∨ t=2) {R : EZ}
    (hs : (1-R)*star R= -R) (hp : (1-R)^p=1-(⟨t,1⟩ : EZ))
    (he : (1+b*R)^p=(⟨1+k*t,k⟩ : EZ)) :
    (1+((-b-1:ℤ):EZ)*R)^p=(⟨1+(-k-1)*t,-k-1⟩ : EZ) := by
  have h : 1+((-b-1:ℤ):EZ)*R = (1-R)*star (1+b*R) := by
    push_cast
    rw [star_add,star_one,star_mul,star_intCast,mul_add,← mul_assoc,hs]
    ring
  rw [h,mul_pow,hp,← star_pow,he,slot_shape ht]

theorem slot_even {p : ℕ} (hp : Nat.Prime p) (h5 : 5≤p) {k t : ℤ}
    (hk : 0<k) (ht : t=1 ∨ t=2) (z : EZ) (he : z^p = (⟨1+k*t,k⟩ : EZ))
    {R : EZ} (him : R.im=1 ∨ R.im= -1) (hs : (1-R)*star R= -R)
    (hr : slot t (R^p)=0) (hw : (1-R)^p=1-(⟨t,1⟩ : EZ)) :
    ∃ b : ℤ, Even b ∧ b ≠ 0 ∧
      (∑ i ∈ range (p+1), (p.choose i : ℤ)*b^i*slot t (R^i))=slot t (R^0) := by
  obtain ⟨a,b,hz⟩ := slot_basis him z
  rw [hz] at he
  have h₀ : a=1 := slot_first hp h5 hr (b:=b) (by rw [he];simp;ring)
  rw [h₀,Int.cast_one] at he
  suffices h : ∃ c j : ℤ, Even c ∧ j ≠ 0 ∧ (1+c*R)^p=(⟨1+j*t,j⟩ : EZ) by
    obtain ⟨c,j,hc,hj,hz'⟩ := h
    refine ⟨c,hc,?_,?_⟩
    · rintro rfl
      have hx := congrArg QuadraticAlgebra.im hz'
      exact hj (by simpa using hx.symm)
    · have hsum := slot_sum t 1 c R p
      rw [Int.cast_one,hz'] at hsum
      simpa [show j*t=t*j by ring] using hsum.symm
  by_cases hb : Even b
  · exact ⟨b,k,hb,hk.ne',he⟩
  rw [Int.even_iff] at hb
  exact ⟨-b-1,-k-1,Int.even_iff.mpr (by omega),by omega,slot_reflect ht hs hw he⟩

end Odd366
#print axioms Odd366.slot_basis
#print axioms Odd366.slot_reflect
#print axioms Odd366.slot_even
