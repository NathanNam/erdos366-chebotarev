import Ordinary

namespace Sieve366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {p : Nat.Primes} {C w s : PadicAlgCl p.val}

/-- A jet-unit denominator transports the full precision of the coefficient. -/
theorem carry (hp : 3 < p.val) (hc : JExact C 5 5)
    (hs : JExact s 0 0) (hw : JExact w 0 0) (hv : VBound p.val (w-s) 5)
    (eq : (w-s)*(w+3*s)^3=C*w^3) :
    JBound (w-s) 5 5 := by
  have v2 : VExact p.val (2 : PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (by omega : p.val ≠ 2)] using (VExact.two (p:=p.val))
  have v4 : VExact p.val (4*s) 0 := by
    have t := (v2.mul v2).mul hs.val
    norm_num at t
    exact t
  have vy := v4.add_of_lt hv (by norm_num)
  rw [show 4*s+(w-s)=w+3*s by ring] at vy
  have h3 : JBound (3:PadicAlgCl p.val) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 3
  have h3s : JBound (3*s) 0 0 := (h3.mul hs.bound).mono (by norm_num) (by norm_num)
  have hy := (hw.bound.add h3s).exact vy
  have hwp : JExact (w^3) 0 0 := by
    simpa using (hw.mono (show (0:ℝ)-0 ≤ 0 by norm_num)).pow_loss 3
  have hyp : JExact ((w+3*s)^3) 0 0 := by
    simpa using (hy.mono (show (0:ℝ)-0 ≤ 0 by norm_num)).pow_loss 3
  have z := (hc.mul hwp).div hyp
  rw [←eq,mul_div_cancel_right₀ _ hyp.val.ne] at z
  exact z.bound.mono (by norm_num) (by norm_num)

theorem special (hp : p.val=5) (b : Bool)
    (hc : JExact C 5 5)
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i-ε b)*(roots i+3*ε b)^3=C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i-ε b)) 5) :
    ∃ i : Fin 4, JBound (roots i-ε b) 5 5 ∧ ∀ j, j≠i → hex.Local p 3.87 (roots j) 0 := by
  have hs : JExact (ε b : PadicAlgCl p.val) 0 0 := by
    cases b
    · exact JExact.one.neg
    · exact JExact.one
  have nz (i : Fin 4) : roots i - ε b ≠ 0 := by
    intro hz
    exact prod.ne (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  choose A hA using fun i => VExact.exists (p:=p.val) (nz i)
  have all (S : Finset (Fin 4)) :
      VExact p.val (∏ i ∈ S, (roots i - ε b)) (∑ i ∈ S, A i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (VExact.one (p:=p.val) (K:=PadicAlgCl p.val))
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (hA i).mul ih
  have tot : (∑ i, A i) = 5 := (all _).unique prod
  have key := fun i => Ordinary366.marked (by omega : 3 < p.val) (by norm_num : (3:ℝ) ≤ 5)
    hs (hc.mono (by norm_num)) (eq i) (hA i)
  have some : ∃ i, A i ≠ 0 := by
    by_contra! allzero
    simp only [allzero, Finset.sum_const_zero] at tot
    linarith
  obtain ⟨i,hi⟩ := some
  refine ⟨i,carry (by omega) hc hs (key i).1 ((key i).2 hi).val (eq i),?_⟩
  intro j _
  refine Local.inactive (m:=0) (D:=0) (by simpa using (key j).1) le_rfl ?_
  norm_num [vd,wild,n,hp]

end
end Sieve366

#print axioms Sieve366.carry
#print axioms Sieve366.special
