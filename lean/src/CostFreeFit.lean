import LineGeometry

/-! At a place of positive contact, the complementary coefficient
has the full norm of the coordinate pair. The requested primitive row
therefore admits an integral chart with weight zero. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
  {f : Flag} {x y : E} {v : PPlace E p.val}

theorem cost_free_fit (h : Nonrational x y) (hc : 0 < contactAt f p v x y) :
    ∃ t : Test p, t.f=f ∧ Fits t (atPlace p v x) (atPlace p v y) := by
  let X := atPlace p v x
  let Y := atPlace p v y
  let M := max ‖X‖ ‖Y‖
  let A := (f.l:ℂ_[p])*X - (f.k:ℂ_[p])*Y
  let B := (f.i:ℂ_[p])*Y - (f.j:ℂ_[p])*X
  have hM : 0 < M := lt_of_lt_of_le
    (norm_pos_iff.mpr ((map_ne_zero_iff _ (atPlace p v).injective).mpr h.1)) (le_max_right ..)
  have hB : ‖B‖ < M := by
    rw [contactAt,logSize,← norm_atPlace,← norm_atPlace,← norm_atPlace,sub_pos,
      map_sub,map_mul,map_mul,map_intCast,map_intCast] at hc
    by_contra! he
    exact hc.not_ge (Real.log_le_log hM he)
  have hx : A*f.i+B*f.k=X := by
    unfold A B
    linear_combination X*(f.det_cast (K:=ℂ_[p]))
  have hy : A*f.j+B*f.l=Y := by
    unfold A B
    linear_combination Y*(f.det_cast (K:=ℂ_[p]))
  have low (i j : ℤ) : ‖A*i+B*j‖ ≤ max ‖A‖ ‖B‖ := by
    apply le_trans (IsUltrametricDist.norm_add_le_max ..)
    rw [norm_mul,norm_mul]
    exact max_le_max (mul_le_of_le_one_right (norm_nonneg _) (Flag.int_bound p i))
      (mul_le_of_le_one_right (norm_nonneg _) (Flag.int_bound p j))
  have hA : M ≤ ‖A‖ := by
    have hmax : M ≤ max ‖A‖ ‖B‖ := max_le
      (by rw [← hx]; exact low _ _) (by rw [← hy]; exact low _ _)
    exact (le_max_iff.mp hmax).resolve_right hB.not_ge
  have hn := hM.trans_le hA
  have hs : VBound p.val (B/A) 0 := by
    rw [VBound,norm_div,neg_zero,Real.rpow_zero]
    exact (div_le_one hn).mpr (hB.le.trans hA)
  refine ⟨⟨f,B/A,0,false⟩,rfl,⟨A,norm_pos_iff.mp hn,hs,?_,?_⟩,le_rfl,by simp⟩
  · change A*((f.i:ℂ_[p])+B/A*f.k)=X
    rw [mul_add,← mul_assoc A (B/A),mul_div_cancel₀ _ (norm_pos_iff.mp hn),hx]
  · change A*((f.j:ℂ_[p])+B/A*f.l)=Y
    rw [mul_add,← mul_assoc A (B/A),mul_div_cancel₀ _ (norm_pos_iff.mp hn),hy]

end
end Global366
#check Global366.cost_free_fit
#print axioms Global366.cost_free_fit
