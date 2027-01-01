import ChainBranch

/-! The coordinate that survives the three sink operations has the
requested order. The free, graded and volume statements concern the same
full row map, which does not depend on the orders or on the cut. -/
namespace Global366.SlotEnergy.Component.Chain
open Matrix TwoLines Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def sourceOrder (t : ℕ) (up : Bool) (q : Lines t → ℕ) :=
  min (min (q (w t up)) (q (hi t))) (q (lo t))

theorem kept_order (t : ℕ) (up : Bool) (q : Lines t → ℕ) :
    orders q (branch t up) (keep t up) =
      if up then max (q (v t)) (sourceOrder t up q)
      else min (q (v t)) (sourceOrder t up q) := by
  rw [branch,orders,orders,orders,orders_append,orders_append]
  have h₁ : (keep t up).val < (hi t).val := by
    cases up <;> simp [keep,hi,v,w]
    omega
  have h₂ : (keep t up).val < (lo t).val := by
    cases up <;> simp [keep,lo,v,w]
  have h₃ : (keep t up).val < (aux t up).val ∨ (aux t up).val+t < (keep t up).val := by
    cases up <;> simp [keep,aux,v,w]
  rw [sink_outside _ _ _ _ _ h₃,sink_outside _ _ _ _ _ (Or.inl h₂),
    sink_outside _ _ _ _ _ (Or.inl h₁)]
  have hv : v t ≠ w t up := by cases up <;> simp [v,w]
  have hl : v t ≠ lo t := by simp [v,lo]
  have hh : v t ≠ hi t := by simp [v,hi]
  have hlw : lo t ≠ w t up := by
    apply ne_of_gt
    cases up <;> simp [lo,w,Fin.lt_def]
  have hlh : lo t ≠ hi t := by
    apply ne_of_lt
    change t+2 < 2*t+3
    omega
  cases up <;> simp [move,keep,sourceOrder,hv,Ne.symm hv,hl,hh,hlw,hlh]

theorem scalar_result {K : Type} [Field K] (σ : K →+* ℂ)
    (t : ℕ) (up : Bool) (q : Lines t → ℕ) :
    let M := full K (branch t up)
    let o := orders q (branch t up)
    (∀ k, LinearIndependent K (atLevel q M.row k)) ∧
    Adapted Fin.val M.row q (1 : Matrix (Lines t) (Lines t) K).row o ∧
    (∀ k, Nonempty (Active o k ≃ Active q k)) ∧
    ∀ k (e : Active o k ≃ Active q k),
      Built ((M.submatrix (fun i => (e i).val) (fun i : Active o k => i.val)).map σ) := by
  obtain ⟨D⟩ := branch_cert σ t up q
  exact ⟨D.free_at,D.adapted (fun _ _ h => h),fun k => ⟨D.activeEquiv k⟩,D.built_minor⟩

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms kept_order
#print axioms scalar_result
