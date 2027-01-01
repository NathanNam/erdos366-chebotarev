import CostReverseScaleCore

/-! A bound on the maximum savings on an ordinary line at every
    integral depth through 456. The lower witness uses only depth
    2m/3 of the derivative, covered by the available depth m-1. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93 Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} {X Y : ℂ_[p]} {t : Test p} {m : ℕ}

theorem cost_reverse_scaled (hp : 5 ≤ p.val) (ht : Fits t X Y)
    (hf : t.f.form=1 ∨ t.f.form=3) (hm : 3 ≤ m) (hM : m ≤ 456)
    (hs : VExact p.val t.s m) (hd : VBound p.val ((prism p).D t.s) ((m:ℝ)-1)) :
    (rate t.f*m - (if t.f.form=1 then 0.150471 else 0.099806)*(m:ℝ)/3) * Real.log p.val ≤
      gridMax X Y := by
  let w := (m:ℝ)*(perDepth t.f:ℝ)/mesh
  have hw : 0 ≤ w := by unfold w; positivity
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hcap : w ≤ m := by
    unfold w perDepth
    split_ifs <;> norm_num [mesh] <;> linarith only [hm']
  have hidx : m * perDepth t.f < 2^42 := by
    unfold perDepth
    split_ifs <;> omega
  have ht' : Fits (chooseWeight t w) X Y := ⟨ht.1,hw,by simp [chooseWeight]⟩
  have hp' : permitted (chooseWeight t w) := Or.inr
    ⟨(below_cutoff_iff t.f).mpr (by omega),m,hs,by rw [ite_eq_left hp]; exact hcap⟩
  have hbox : BoxLocal X Y (chooseWeight t w) :=
    ⟨ht',hp',rfl,m*perDepth t.f,hidx,by rw [Nat.cast_mul]; rfl⟩
  refine le_trans ?_ (reverse_box_max hbox)
  rw [net,fitted_direct ht']
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  have hd' : VBound p.val ((prism p).D t.s) ((m:ℝ)/3*2) :=
    hd.mono (by linarith only [hm'])
  have hi := usual (prism p) (Nat.cast_nonneg m) hs.bound hd'
  have hu := direct_large (prism p) (by omega) (cells _ t.s ht.1.choose_spec.2.1) hw hi
  exact (reverse_scaled_bands t.f hf m (Nat.cast_nonneg m)).trans (sub_le_sub hu le_rfl)

end
end Global366
#print axioms Global366.cost_reverse_scaled
