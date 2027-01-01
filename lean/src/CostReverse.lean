import CostReverseCore

/-! Lower bounds for the actual finite maximum from a single fitted
    line of either form. No choice of grid maximizer is needed. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93 Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Nat.Primes} {X Y : ℂ_[p]} {t : Test p}

theorem reverse_box_max (ht : BoxLocal X Y t) : net t ≤ gridMax X Y := by
  have he : boxValues X Y = ↑(gridList X Y) := by
    ext x
    exact mem_gridList.symm
  exact le_csSup (by rw [he]; exact (gridList X Y).finite_toSet.bddAbove) ⟨t,ht,rfl⟩

theorem cost_reverse_bound (hp : 5 ≤ p.val) (ht : Fits t X Y)
    (hf : t.f.form=1 ∨ t.f.form=3) (hs : VExact p.val t.s 3)
    (hd : VBound p.val ((prism p).D t.s) 2) :
    (rate t.f*3 - (if t.f.form=1 then 0.150471 else 0.099806)) * Real.log p.val ≤
      gridMax X Y := by
  let w := (reverseIndex t.f:ℝ)/mesh
  have hw : 0 ≤ w := by unfold w; positivity
  have hcap : w ≤ 3 := by unfold w reverseIndex; split_ifs <;> norm_num [mesh]
  have hidx : reverseIndex t.f < 2^42 := by unfold reverseIndex; split_ifs <;> decide
  have ht' : Fits (chooseWeight t w) X Y := ⟨ht.1,hw,by simp [chooseWeight]⟩
  have hp' : permitted (chooseWeight t w) := Or.inr
    ⟨(below_cutoff_iff t.f).mpr (by omega),3,hs,by rw [ite_eq_left hp]; exact hcap⟩
  have hbox : BoxLocal X Y (chooseWeight t w) :=
    ⟨ht',hp',rfl,reverseIndex t.f,hidx,rfl⟩
  refine le_trans ?_ (reverse_box_max hbox)
  rw [net,fitted_direct ht']
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  have hi := usual (prism p) (by norm_num : (0:ℝ) ≤ 3) hs.bound hd
  have hu := direct_large (prism p) (by omega) (cells _ t.s ht.1.choose_spec.2.1) hw hi
  exact (reverse_witness t.f hf).trans (sub_le_sub hu le_rfl)

theorem cost_reverse (hp : 5 ≤ p.val) (ht : Fits t X Y)
    (hf : t.f.form=1 ∨ t.f.form=3) (hs : VExact p.val t.s 3)
    (hd : VExact p.val ((prism p).D t.s) 2) :
    (rate t.f*3 - (if t.f.form=1 then 0.150471 else 0.099806)) * Real.log p.val ≤
      gridMax X Y :=
  cost_reverse_bound hp ht hf hs hd.bound

end
end Global366
#print axioms Global366.reverse_box_max
#print axioms Global366.cost_reverse_bound
#print axioms Global366.cost_reverse
