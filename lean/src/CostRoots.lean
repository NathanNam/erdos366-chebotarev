import CostJet

/-! The six shortest rows have zeroes at sixth roots of unity.
The quotient of the two linear coefficients need not be chosen. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
variable {F : Fontaine p} {x y z U ζ s A : ℂ_[p]} {a m : ℕ} {c : ℝ}

variable {f : Flag}

theorem cover_UJet (F : Fontaine p) (ha : 0<a) (hp : 5 ≤ p.val)
    (hm : 3 ≤ a.factorization p.val)
    (hu : FullPoly ((-(a:ℤ):ℤ):ℂ_[p]) U = 0) : UJet F U := by
  let w := ((-(a:ℤ):ℤ):ℂ_[p])
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq (w+1) (show 0<2 by decide)
  let g := fun Y : ℂ_[p] => (U^3)^4-8*Y*(U^3)^3+18*(U^3)^2-27
  have he : g X * g (-X) = 0 := by
    rw [← hu]
    unfold g FullPoly
    unfold w at hX
    linear_combination -64*U^18*hX
  obtain ⟨Y,hY,hy⟩ : ∃ Y : ℂ_[p], Y^2=w+1 ∧ g Y=0 := by
    rcases mul_eq_zero.mp he with h|h
    · exact ⟨X,hX,h⟩
    · exact ⟨-X,by rw [neg_sq,hX],h⟩
  have ha' : VExact p.val w (a.factorization p.val) := by simpa [w] using (valNat p ha).neg
  obtain ⟨_,_,_,k⟩ := quarticLarge F (by omega) (by exact_mod_cast hm) ha' hY
  exact (k _ hy).2.2.1 U rfl

def dual (f : Flag) (ζ : ℂ_[p]) := (f.j:ℂ_[p])-f.i*ζ

theorem six_coeff (hz : ζ^2+ζ+1=0) (hf : f.form = 1 ∨ f.form = 3) :
    f.coeff ζ ^ 6 = dual f ζ ^ 6 := by
  have lst : ∀ r ∈ shortLines, lineForm r = 1 ∨ lineForm r = 3 →
      r.1*r.2*(r.1+r.2)*(r.2-r.1)*(2*r.2+r.1)*(r.2+2*r.1)=0 := by decide +kernel
  have he : f.i*f.j*(f.i+f.j)*(f.j-f.i)*(2*f.j+f.i)*(f.j+2*f.i)=0 := by
    rcases shortFlag_mem f ((below_cutoff_iff f).mpr (by omega)) with h|h
    · exact lst _ h hf
    · have he := lst _ h (by simpa [Flag.form,lineForm] using hf)
      dsimp only at he
      linear_combination he
  have h : (f.i:ℂ_[p])*f.j*(f.i+f.j)*(f.j-f.i)*(2*f.j+f.i)*(f.j+2*f.i)=0 := by
    exact_mod_cast he
  let i := (f.i:ℂ_[p])
  let j := (f.j:ℂ_[p])
  have hpow (t : ℂ_[p]) (ht : t^2+t+1=0) :
      (j-i*t)^3 = j^3 - i^3 - 3*j*i^2 - 3*i*j*(i+j)*t := by
    linear_combination 3*j*i^2*ht-i^3*zetaCube ht
  have hz2 : (ζ^2)^2+ζ^2+1=0 := by linear_combination (ζ^2-ζ+1)*hz
  change (j-i*ζ^2)^6 = (j-i*ζ)^6
  rw [show 6=3*2 by decide,pow_mul,pow_mul,hpow _ hz2,hpow _ hz]
  rw [show ζ^2 = -ζ-1 by linear_combination hz]
  change i*j*(i+j)*(j-i)*(2*j+i)*(j+2*i)=0 at h
  linear_combination 3*(2*ζ+1)*h

theorem coeff_units (F : Fontaine p) (hp : 5 ≤ p.val) (hz : ζ^2+ζ+1=0)
    (hf : f.form=1 ∨ f.form=3) : UJet F (f.coeff ζ) ∧ UJet F (dual f ζ) := by
  have hi := integralZeta F (by omega) hz
  have hl := f.integralCoeff F hi
  have hr : Integral F (dual f ζ) := (integralInt F f.j).sub ((integralInt F f.i).mul hi)
  have h : VExact p.val (f.coeff ζ * dual f ζ) 0 := by
    have e : f.coeff ζ * dual f ζ = (f.form:ℂ_[p]) := by
      unfold Flag.coeff dual Flag.form
      push_cast
      linear_combination -(f.i:ℂ_[p])*f.j*hz+(f.i:ℂ_[p])^2*zetaCube hz
    rw [e]
    rcases hf with h|h
    · rw [h,Int.cast_one]; exact .one
    · rw [h,Int.cast_ofNat]; exact unit3 (by omega)
  obtain ⟨hx,hy⟩ := unitsOfProduct hl.1 hr.1 h
  exact ⟨⟨hx,hl.2⟩,⟨hy,hr.2⟩⟩

theorem factor6 (F : Fontaine p) (hp : 5 ≤ p.val)
    (hx : UJet F x) (hy : UJet F y) (hc : 0<c) (hd : VExact p.val (x-y) c) :
    ∃ w : ℂ_[p], UJet F w ∧ x^6-y^6=(x-y)*w := by
  have h2 := unit2 (p:=p) (by omega)
  have h3 := unit3 (p:=p) (by omega)
  have u : UJet F (x+y) := by
    refine ⟨?_,(hx.ok.add hy.ok).2⟩
    have h := (h2.mul hy.1).add_of_lt hd.bound (by linarith)
    convert h using 1 <;> ring
  have i : Integral F (x^2+x*y+y^2) := (hx.ok.sq.add (hx.ok.mul hy.ok)).add hy.ok.sq
  have j : Integral F (x^2-x*y+y^2) := (hx.ok.sq.sub (hx.ok.mul hy.ok)).add hy.ok.sq
  have v : UJet F (x^2+x*y+y^2) := by
    refine ⟨?_,i.2⟩
    have h := (h3.mul (hy.pow 2).1).add_of_lt
      (hd.bound.mul (u.ok.1.add hy.ok.1)) (by linarith)
    convert h using 1 <;> ring
  have w : UJet F (x^2-x*y+y^2) := by
    refine ⟨?_,j.2⟩
    have h := (hy.pow 2).1.add_of_lt (hx.ok.1.mul hd.bound) (by linarith)
    convert h using 1; ring
  exact ⟨_,(u.mul v).mul w,by ring⟩

end Cost
end
end Global366

#print axioms Global366.Cost.cover_UJet
#print axioms Global366.Cost.six_coeff
#print axioms Global366.Cost.factor6
