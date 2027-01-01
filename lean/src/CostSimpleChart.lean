import Point

/-! At a simple predecessor prime, a change of fitted integral chart
preserves the negative depth of the first coefficient. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Cost
variable {p : Nat.Primes} (F : Fontaine p) {x y z : ℂ_[p]}

private theorem product_mod_zero (hx : VBound p.val x 0) (hy : VBound p.val y 0) :
    VBound p.val (F.D (x*y) - x*F.D y - y*F.D x) 0 := by
  have q := F.D_mul x y
  rw [← norm_mul] at q
  exact q.trans (show VBound p.val (x*y) 0 by simpa using hx.mul hy)

private theorem affine_mod_zero (hx : VBound p.val x 0) (hy : Integral F y)
    (hz : Integral F z) :
    VBound p.val (F.D (x*y+z) - y*F.D x) 0 := by
  have a := D_shift F (show VBound p.val (x*y) 0 by simpa using hx.mul hy.1) hz.1 hz.2
  have b := product_mod_zero F hx hy.1
  have c : VBound p.val (x*F.D y) 0 := by simpa using hx.mul hy.2
  apply ((a.add b).add c).congr
  ring

/-- Write the coordinates in the fitted basis as A, A·s. The product
of A with the slope difference b − s·a is ζ − ζ², a unit. Thus both
factors are units, and A·D(s) ≡ (b − s·a)·D(U) modulo the integers. -/
theorem simple_chart {ζ U : ℂ_[p]} {t : Test p}
    (hp : 5 ≤ p.val) (hz : ζ^2+ζ+1=0) (hu : VExact p.val U 0)
    (hd : VExact p.val (F.D U) (-1/2)) (ht : Fits t (1-U) (ζ-ζ^2*U)) :
    VExact p.val (F.D t.s) (-1/2) := by
  obtain ⟨A,_,hs,hx,hy⟩ := ht.1
  let a := ζ^2*t.f.k-t.f.l
  let b := (t.f.j:ℂ_[p])-t.f.i*ζ^2
  let c := (t.f.l:ℂ_[p])-ζ*t.f.k
  let d := (t.f.i:ℂ_[p])*ζ-t.f.j
  have hA : A=U*a+c := by
    unfold a c
    linear_combination t.f.l*hx - t.f.k*hy - A*t.f.det_cast (K:=ℂ_[p])
  have hB : A*t.s=U*b+d := by
    unfold b d
    linear_combination t.f.i*hy - t.f.j*hx - A*t.s*t.f.det_cast (K:=ℂ_[p])
  have hρ : A*(b-t.s*a)=ζ-ζ^2 := by
    unfold a b
    linear_combination hy-ζ^2*hx
  have zi := integralZeta F (by omega) hz
  have ia : Integral F a := (zi.sq.mul (integralInt F _)).sub (integralInt F _)
  have ib : Integral F b := t.f.integralCoeff F zi
  have ic : Integral F c := (integralInt F _).sub (zi.mul (integralInt F _))
  have id' : Integral F d := ((integralInt F _).mul zi).sub (integralInt F _)
  have va : VBound p.val A 0 := by
    rw [hA]
    exact (show VBound p.val (U*a) 0 by simpa using hu.bound.mul ia.1).add ic.1
  have vb : VBound p.val (b-t.s*a) 0 :=
    ib.1.sub (by simpa using hs.mul ia.1)
  obtain ⟨uA,uB⟩ := unitsOfProduct va vb (by rw [hρ]; exact rhoUnit (by omega) hz)
  have hda := affine_mod_zero F hu.bound ia ic
  have hdb := affine_mod_zero F hu.bound ib id'
  rw [← hA] at hda
  rw [← hB] at hdb
  have hsa : VBound p.val (t.s*(F.D A-a*F.D U)) 0 := by simpa using hs.mul hda
  have err : VBound p.val (A*F.D t.s-(b-t.s*a)*F.D U) 0 := by
    apply ((hdb.sub (product_mod_zero F va hs)).sub hsa).congr
    ring
  have res := (uB.mul hd).add_of_lt err (by norm_num)
  rw [add_sub_cancel,zero_add] at res
  simpa only [mul_div_cancel_left₀ _ uA.ne,sub_zero] using res.div uA

end Cost
end
end Global366
#check Global366.Cost.simple_chart
#print axioms Global366.Cost.simple_chart
