import FactorEnd
import SieveGain

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {p : Nat.Primes} {C w : PadicAlgCl p.val}

/-- On a nonselected branch w+3s has valuation one. Thus w+s differs
    from the unit -2s by a term of positive valuation. -/
private theorem distances (hp : 3<p.val) (b : Bool) (hc : JExact C 3 2)
    (hs : JExact (ε b : PadicAlgCl p.val) 0 0) (hw : VExact p.val w 0)
    (eq : (w-ε b)*(w+3*ε b)^3=C*w^3) (ha : VExact p.val (w-ε b) 0) :
    ‖w-1‖=1 ∧ ‖w+1‖=1 := by
  have hn := mul_ne_zero hc.val.ne (pow_ne_zero 3 hw.ne)
  rw [← eq] at hn
  have nz : w+3*ε b ≠ 0 := fun hz => hn (by rw [hz,zero_pow (by decide),mul_zero])
  obtain ⟨u,hu⟩ := VExact.exists (p:=p.val) nz
  have e := ha.mul (hu.pow 3)
  rw [eq] at e
  have v := e.unique (hc.val.mul (hw.pow 3))
  norm_num at v
  have h2 : VExact p.val (2 : PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (by omega : p.val ≠ 2)] using (VExact.two (p:=p.val))
  have hplus := (h2.mul hs.val).neg.add_of_lt hu.bound (by linarith)
  rw [show -(2*ε b)+(w+3*ε b)=w+ε b by ring, zero_add] at hplus
  have mx : ‖w-ε b‖=1 := by simpa [VExact] using ha
  have px : ‖w+ε b‖=1 := by simpa [VExact] using hplus
  cases b
  · simpa [ε,sub_eq_add_neg] using And.intro px mx
  · exact ⟨mx,px⟩

/-- The order-three product forces all depth onto a single branch. -/
theorem isolate (hp : 3<p.val) (b : Bool) (hc : JExact C 3 2)
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i-ε b)*(roots i+3*ε b)^3=C*(roots i)^3)
    (prod : VExact p.val (∏ i,(roots i-ε b)) 3) :
    ∃ i, JExact (roots i-ε b) 3 2 ∧ JExact (roots i) 0 0 ∧
      ∀ j, j≠i → VExact p.val (roots j) 0 ∧ ‖roots j-1‖=1 ∧ ‖roots j+1‖=1 := by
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
  have tot : (∑ i, A i) = 3 := (all _).unique prod
  have key := fun i => Ordinary366.marked hp (le_refl (3:ℝ)) hs
    (hc.mono (by norm_num)) (eq i) (hA i)
  have nn (i : Fin 4) : 0 ≤ A i :=
    (hA i).bound_iff.mp ((key i).1.val.bound.sub hs.val.bound)
  have some : ∃ i, A i ≠ 0 := by
    by_contra! allzero
    simp only [allzero,Finset.sum_const_zero] at tot
    linarith
  obtain ⟨i,hi⟩ := some
  have hm : JBound (roots i-ε b) 3 2 := by
    simpa only [show (3:ℝ)-1=2 by norm_num] using (key i).2 hi
  have lb : 3 ≤ A i := (hA i).bound_iff.mp hm.val
  have ub := Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)
  have ei : A i = 3 := le_antisymm (ub.trans_eq tot) lb
  refine ⟨i,hm.exact (ei ▸ hA i),(key i).1,?_⟩
  intro j hj
  have tej := Finset.add_sum_erase Finset.univ A (Finset.mem_univ i)
  have uj := Finset.single_le_sum (fun k _ => nn k)
    (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  have ej : A j = 0 := by linarith [nn j]
  exact ⟨(key j).1.val,distances hp b hc hs (key j).1.val (eq j) (ej ▸ hA j)⟩

end
end Full366
#print axioms Full366.isolate
