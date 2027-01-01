import CostRoots

/-! Exact contact and first differential for each fitted chart on
one of the six short lines. -/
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

theorem chart_id (h : Chart p (1-U) (ζ-ζ^2*U) f s A) :
    A = f.first ζ U ∧ f.coeff ζ * U - dual f ζ = s*A := by
  have hi := h.2.2.1
  have hj := h.2.2.2
  constructor
  · unfold Flag.first
    rw [← hi,← hj]
    linear_combination -A * (f.det_cast (K:=ℂ_[p]))
  · unfold Flag.coeff dual
    linear_combination (f.j:ℂ_[p])*hi-(f.i:ℂ_[p])*hj + s*A*(f.det_cast (K:=ℂ_[p]))

theorem chart_unit (hp : 5 ≤ p.val) (hz : ζ^2+ζ+1=0)
    (hU : UJet F U) (h : Chart p (1-U) (ζ-ζ^2*U) f s A) : UJet F A := by
  have zi := integralZeta F (by omega) hz
  have hi : Integral F A := (chart_id h).1.symm ▸ f.integralFirst F zi hU.ok
  have b (i k : ℤ) : VBound p.val ((i:ℂ_[p])+s*k) 0 :=
    (integralInt F i).1.add (by simpa using h.2.1.mul (integralInt F k).1)
  have hB := (b f.j f.l).sub (by simpa using zi.sq.1.mul (b f.i f.k) :
      VBound p.val (ζ^2*((f.i:ℂ_[p])+s*f.k)) 0)
  have hA : VExact p.val (A*((f.j+s*f.l)-ζ^2*(f.i+s*f.k))) 0 := by
    rw [mul_sub,← mul_assoc,mul_comm A (ζ^2),mul_assoc,h.2.2.1,h.2.2.2]
    convert rhoUnit (by omega : 3<p.val) hz using 1
    ring
  exact ⟨(unitsOfProduct hi.1 hB hA).1, hi.2⟩

theorem chart_order (F : Fontaine p) (ha : 0<a) (hp : 5 ≤ p.val)
    (hm : 3 ≤ a.factorization p.val) (hz : ζ^2+ζ+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):ℂ_[p]) U = 0) (hf : f.form = 1 ∨ f.form = 3)
    (h : Chart p (1-U) (ζ-ζ^2*U) f s A)
    (hc : 0<c) (hs : VExact p.val s c) : JetOrder F s (a.factorization p.val) := by
  have hU := cover_UJet F ha hp hm hu
  have hA := chart_unit hp hz hU h
  obtain ⟨hx,hy⟩ := coeff_units F hp hz hf
  have he := (chart_id h).2
  have hd : VExact p.val (f.coeff ζ * U - dual f ζ) c := by
    rw [he]; simpa using hs.mul hA.1
  obtain ⟨w,hw,hw'⟩ := factor6 F hp (hx.mul hU) hy hc hd
  rw [mul_pow,← six_coeff hz hf,he] at hw'
  have hh : f.coeff ζ^6 * (U^6-1) = s*A*w := by rw [mul_sub,mul_one,hw']
  have hu6 : VExact p.val (U^6-1) c := by
    have h6 : VExact p.val (s*A*w) c := by simpa using (hs.mul hA.1).mul hw.1
    rw [← hh] at h6
    simpa only [mul_div_cancel_left₀ _ (hx.pow 6).1.ne,sub_zero] using h6.div (hx.pow 6).1
  have hu9 : UJet F (U^6-9) := by
    have hi : Integral F 9 := by simpa using integralInt F 9
    refine ⟨?_,((hU.pow 6).ok.sub hi).2⟩
    convert (unit8 (p:=p) (by omega)).neg.add_of_lt hu6.bound hc using 1
    ring
  have h64 : UJet F (-64) := by
    refine ⟨?_,by simpa using intD F (-64)⟩
    have H := ((unit8 (p:=p) (by omega)).pow 2).neg
    norm_num at H
    exact H
  have hr := (nat_order F ha).mul ((h64.mul (hU.pow 18)).mul (hx.pow 6))
  have H : (a:ℂ_[p]) * (-64*U^18*f.coeff ζ^6) = s * (A*w*(U^6-9)^3) := by
    unfold FullPoly at hu
    push_cast at hu
    linear_combination -(f.coeff ζ^6)*hu+(U^6-9)^3*hh
  rw [H] at hr
  exact hr.cancel ((hA.mul hw).mul (hu9.pow 3))

theorem contact_order {Z u : E} {v : PPlace E p.val} {t : Test p}
    (ha : 0<a) (hp : 5 ≤ p.val) (hm : 3 ≤ a.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (hf : t.f.form = 1 ∨ t.f.form = 3)
    (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)))
    (hd : 0 < contactAt t.f p v (1-u) (Z-Z^2*u)) :
    JetOrder (prism p) t.s (a.factorization p.val) ∧
    contactAt t.f p v (1-u) (Z-Z^2*u) = (a.factorization p.val:ℝ)*Real.log p.val := by
  obtain ⟨c,hc,he⟩ := contact_depth (a:=t.f) hn ht (by rw [sameLine,mul_comm])
  have hc' : 0 < c := pos_of_mul_pos_left (he ▸ hd : 0 < c * Real.log p.val)
    (Real.log_natCast_nonneg _)
  let σ := atPlace p v
  have hZ : (σ Z)^2+σ Z+1=0 := by simpa using congrArg σ hz
  have hU : FullPoly ((-(a:ℤ):ℤ):ℂ_[p]) (σ u)=0 := by
    simpa [FullPoly,map_ofNat] using congrArg σ hu
  obtain ⟨A,hA⟩ := ht.1
  rw [map_sub,map_one,map_sub,map_mul,map_pow] at hA
  have hj := chart_order (prism p) ha hp hm hZ hU hf hA hc' hc
  exact ⟨hj, by rw [he,hc.unique hj.1]⟩

end Cost
end
end Global366

#print axioms Global366.Cost.chart_order
#print axioms Global366.Cost.contact_order
