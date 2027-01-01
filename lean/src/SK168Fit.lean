import SK168Action
import SK168Conj

namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 Fontaine93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600

/-- A change of embedding moves only the slope. The integer basis,
weight and reading order are unchanged. -/
theorem fits_move {p : Nat.Primes} (A : LiftAction (prism p))
    {x y : ℂ_[p]} {t : Test p} (ht : Fits t x y) :
    Fits { t with s := A.g t.s } (A.g x) (A.g y) := by
  obtain ⟨⟨a,ha,hs,hx,hy⟩,hw⟩ := ht
  refine ⟨⟨A.g a,(map_ne_zero_iff _ A.g.injective).mpr ha,?_,?_,?_⟩,hw⟩
  · change VBound p.val (A.g t.s) 0
    simpa only [VBound,A.norm] using hs
  · simpa only [map_mul,map_add,map_intCast] using congrArg A.g hx
  · simpa only [map_mul,map_add,map_intCast] using congrArg A.g hy

/-- For an arbitrary embedding the fitted slope is the image of a
ratio in the number field. The flag has determinant one. -/
theorem fits_algebraic {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    (σ : F →ₐ[ℚ] ℂ_[p]) {x y : F} {t : Test p} (ht : Fits t (σ x) (σ y)) :
    IsAlgebraic ℚ t.s := by
  obtain ⟨a,ha,_,hx,hy⟩ := ht.1
  have hd := t.f.det_cast (K:=ℂ_[p])
  have den : σ ((t.f.l:F)*x - t.f.k*y) = a := by
    rw [map_sub,map_mul,map_mul,map_intCast,map_intCast,← hx,← hy]
    linear_combination a * hd
  have hs : t.s = σ (((t.f.i:F)*y - t.f.j*x) / ((t.f.l:F)*x - t.f.k*y)) := by
    rw [map_div₀,den,eq_div_iff ha,map_sub,map_mul,map_mul,map_intCast,map_intCast,← hx,← hy]
    linear_combination -a * t.s * hd
  rw [hs]
  exact IsAlgebraic.algHom _ (Algebra.IsAlgebraic.isAlgebraic _)

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.fits_move
#print axioms Global366.SlotEnergy.fits_algebraic
