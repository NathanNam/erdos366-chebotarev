import CostSimpleScoreCore

/-! The maximum is the zero-weight value whenever form-one flags have
    zero contact. No condition on contacts of forms three and seven
    enters the equality. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
variable {x y : E} {t : Test p}

theorem simple_lower_bound (hn : Nonrational x y) (hp : 5 ≤ p.val) (v : PPlace E p.val)
    (hd : ∀ t : Test p, Fits t (atPlace p v x) (atPlace p v y) →
      VBound p.val ((prism p).D t.s) (-1/2)) :
    -(4/15)*log p.val ≤ gridMax (atPlace p v x) (atPlace p v y) := by
  obtain ⟨t,ht,he,hmax⟩ := grid_greatest hn p v
  let u := chooseWeight t 0
  have hu : BoxLocal (atPlace p v x) (atPlace p v y) u :=
    ⟨⟨ht.1.1,le_rfl,by simp [u,chooseWeight]⟩,Or.inl rfl,rfl,0,by decide,by simp [u,chooseWeight]⟩
  have hs := ht.1.1.choose_spec.2.1
  have hi := usual (prism p) le_rfl hs (hd t ht.1)
  have hh := direct_large (prism p) (by omega) (cells _ t.s hs) le_rfl hi
  rw [simple_bands_zero le_rfl] at hh
  refine le_trans ?_ ((hmax u hu).trans_eq he)
  rw [net,fitted_direct hu.1]
  change _ ≤ (direct (prism p) t.s 0 - 0*flagHeight t.f)*log p.val
  rw [zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg _)

theorem simple_grid_lower (hn : Nonrational x y) (hp : 5 ≤ p.val) (v : PPlace E p.val)
    (hd : ∀ t : Test p, Fits t (atPlace p v x) (atPlace p v y) →
      VExact p.val ((prism p).D t.s) (-1/2)) :
    -(4/15)*log p.val ≤ gridMax (atPlace p v x) (atPlace p v y) :=
  simple_lower_bound hn hp v (fun t ht => (hd t ht).bound)

theorem simple_net_le (hn : Nonrational x y) (hp : 5 ≤ p.val) (v : PPlace E p.val)
    (ht : Fits t (atPlace p v x) (atPlace p v y))
    (hd : VExact p.val ((prism p).D t.s) (-1/2))
    (hz : ∀ f ∈ shortList, f.form=1 → contactAt f p v x y = 0) :
    net t ≤ -(4/15)*log p.val := by
  obtain ⟨c,hc,he⟩ := contact_depth (a:=t.f) hn ht (mul_comm _ _)
  have hc0 := hc.bound_iff.mp ht.1.choose_spec.2.1
  rw [net,fitted_direct ht]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  by_cases hf : t.f.form=1
  · obtain ⟨f,hf',hl⟩ := shortList_mem t.f ((below_cutoff_iff t.f).mpr (by omega))
    have heq : f.form = t.f.form := by
      rcases same_sign hl with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Flag.form,hi,hj]
    rw [← same_contact hl,hz f hf' (heq.trans hf)] at he
    have hlp := log_pos (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt)
    have hzero := (mul_eq_zero.mp he.symm).resolve_right hlp.ne'
    rw [hzero] at hc
    have hu := unitSlope (prism p) hp hc ht.2.1
    rw [largeExact (prism p) hp le_rfl hc le_rfl hd.bound (Or.inr hd),
      simple_bands_zero le_rfl] at hu
    exact (sub_le_self _ (mul_nonneg ht.2.1 (height_flag_pos _).le)).trans hu
  rw [largeExact (prism p) hp hc0 hc ht.2.1 hd.bound (Or.inr hd)]
  linarith only [simple_bands_le c ht.2.1,mul_le_mul_of_nonneg_left (simple_fee hf) ht.2.1,ht.2.1]

theorem simple_grid_eq (hn : Nonrational x y) (hp : 5 ≤ p.val) (v : PPlace E p.val)
    (hd : ∀ t : Test p, Fits t (atPlace p v x) (atPlace p v y) →
      VExact p.val ((prism p).D t.s) (-1/2))
    (hz : ∀ f ∈ shortList, f.form=1 → contactAt f p v x y = 0) :
    gridMax (atPlace p v x) (atPlace p v y) = -(4/15)*log p.val := by
  obtain ⟨t,ht,he,_⟩ := grid_greatest hn p v
  exact le_antisymm (he.symm.trans_le (simple_net_le hn hp v ht.1 (hd t ht.1) hz))
    (simple_grid_lower hn hp v hd)

end Cost
end
end Global366
#print axioms Global366.Cost.simple_lower_bound
#print axioms Global366.Cost.simple_grid_lower
#print axioms Global366.Cost.simple_net_le
#print axioms Global366.Cost.simple_grid_eq
