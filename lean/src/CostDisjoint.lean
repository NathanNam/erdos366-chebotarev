import BalanceWindow

/-! A positive contact at p ≥ 5 singles out at most one of the six
shortest rows. Local lower bounds therefore add over those rows
without double counting the best value at any one place. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
  {f g : Flag} {x y : E} {r₁ r₃ : ℝ}

def costDet (f g : Flag) : ℤ := f.i*g.j-f.j*g.i

private theorem six_det_list :
    ∀ a ∈ shortLines, (lineForm a = 1 ∨ lineForm a = 3) →
    ∀ b ∈ shortLines, (lineForm b = 1 ∨ lineForm b = 3) → a ≠ b →
      let d := a.1*b.2-a.2*b.1
      d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 := by decide +kernel

theorem cost_det_unit (hp : 5 ≤ p.val)
    (hf : f ∈ shortList) (hf' : f.form = 1 ∨ f.form = 3)
    (hg : g ∈ shortList) (hg' : g.form = 1 ∨ g.form = 3)
    (hne : f ≠ g) : ‖(costDet f g : ℂ_[p])‖ = 1 := by
  let row := fun k : Flag => (k.i,k.j)
  obtain ⟨a,_,rfl⟩ := mem_image.mp hf
  obtain ⟨b,_,rfl⟩ := mem_image.mp hg
  have hrow (i : ↥shortLines) : row (shortRepresentative i.val i.property) = i.val :=
    (shortLines_realized i.val i.property).choose_spec.1
  have hr (k : Flag) : lineForm (row k) = k.form := rfl
  rw [← hr,hrow] at hf' hg'
  have hab : a.val ≠ b.val := fun e => hne (by cases Subtype.ext e; rfl)
  have hc := six_det_list a.val a.prop hf' b.val b.prop hg' hab
  have hd (u v : Flag) : costDet u v = (row u).1*(row v).2-(row u).2*(row v).1 := rfl
  have h₂ : ‖(2:ℂ_[p])‖ = 1 := by
    simpa only [VExact,neg_zero,Real.rpow_zero] using unit2 (show 3 < p.val by omega)
  have h₃ : ‖(3:ℂ_[p])‖ = 1 := by
    simpa only [VExact,neg_zero,Real.rpow_zero] using unit3 (show 3 < p.val by omega)
  rw [hd,hrow,hrow]
  rcases hc with h|h|h|h|h|h <;> rw [h] <;> simp [h₂,h₃]

private theorem cost_det_small (hn : Nonrational x y) (v : PPlace E p.val)
    (hf : 0 < contactAt f p v x y) :
    ‖(f.i:ℂ_[p])*atPlace p v y - (f.j:ℂ_[p])*atPlace p v x‖ <
      max ‖atPlace p v x‖ ‖atPlace p v y‖ := by
  rw [contactAt,logSize,← norm_atPlace,← norm_atPlace,← norm_atPlace,sub_pos,
    map_sub,map_mul,map_mul,map_intCast,map_intCast] at hf
  by_contra! h
  exact hf.not_ge (Real.log_le_log (lt_of_lt_of_le
    (norm_pos_iff.mpr ((map_ne_zero_iff _ (atPlace p v).injective).mpr hn.1)) (le_max_right ..)) h)

/-- The two rows are unimodular over ℤ_p for p ≥ 5 whenever they
are distinct. If both determinants were small, so would be x and y. -/
theorem cost_disjoint (hp : 5 ≤ p.val) (hn : Nonrational x y) (v : PPlace E p.val)
    (hf : f ∈ shortList) (hf' : f.form = 1 ∨ f.form = 3)
    (hg : g ∈ shortList) (hg' : g.form = 1 ∨ g.form = 3)
    (hf0 : 0 < contactAt f p v x y) (hg0 : 0 < contactAt g p v x y) :
    f = g := by
  by_contra hne
  have hd := cost_det_unit hp hf hf' hg hg' hne
  let X := atPlace p v x
  let Y := atPlace p v y
  let M := max ‖X‖ ‖Y‖
  let det := fun k : Flag => (k.i:ℂ_[p])*Y - (k.j:ℂ_[p])*X
  have small (i j : ℤ) : ‖(i:ℂ_[p])*det f-(j:ℂ_[p])*det g‖ < M := by
    rw [sub_eq_add_neg]
    apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
    rw [norm_neg,norm_mul,norm_mul]
    exact max_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (Flag.int_bound p i)).trans_lt (cost_det_small hn v hf0))
      ((mul_le_of_le_one_left (norm_nonneg _) (Flag.int_bound p j)).trans_lt (cost_det_small hn v hg0))
  have hx : ‖X‖ < M := by
    rw [← one_mul ‖X‖,← hd,← norm_mul,
      show (costDet f g:ℂ_[p])*X = (g.i:ℂ_[p])*det f-(f.i:ℂ_[p])*det g by
        unfold det costDet; push_cast; ring]
    exact small _ _
  have hy : ‖Y‖ < M := by
    rw [← one_mul ‖Y‖,← hd,← norm_mul,
      show (costDet f g:ℂ_[p])*Y = (g.j:ℂ_[p])*det f-(f.j:ℂ_[p])*det g by
        unfold det costDet; push_cast; ring]
    exact small _ _
  exact (lt_irrefl M) (max_lt hx hy)

private def pay (r₁ r₃ : ℝ) (f : Flag) : ℝ :=
  if f.form=1 then r₁ else if f.form=3 then r₃ else 0

private theorem cost_disjoint_local (hp : 5 ≤ p.val) (hn : Nonrational x y)
    (v : PPlace E p.val) {w : ℝ} (h0 : 0 ≤ w)
    (h : ∀ f ∈ shortList, (f.form=1 ∨ f.form=3) → 0 < contactAt f p v x y →
      (if f.form=1 then r₁ else r₃) * contactAt f p v x y ≤ w) :
    ∑ f ∈ shortList, pay r₁ r₃ f * contactAt f p v x y ≤ w := by
  have key (f : Flag) (he : pay r₁ r₃ f * contactAt f p v x y ≠ 0) :
      (f.form = 1 ∨ f.form = 3) ∧ 0 < contactAt f p v x y := by
    refine ⟨?_,lt_of_le_of_ne (contact_nonneg f hn p v)
      (Ne.symm (right_ne_zero_of_mul he))⟩
    by_contra! hn'
    exact he (by simp [pay,hn'.1,hn'.2])
  by_cases hex : ∃ f ∈ shortList, pay r₁ r₃ f * contactAt f p v x y ≠ 0
  · obtain ⟨f,hf,he⟩ := hex
    obtain ⟨hm,hc⟩ := key f he
    rw [sum_eq_single_of_mem f hf]
    · have h' := h f hf hm hc
      rcases hm with heq|heq <;> simpa [pay,heq] using h'
    · intro g hg hne
      by_contra hbad
      obtain ⟨hm',hc'⟩ := key g hbad
      exact hne (cost_disjoint hp hn v hg hm' hf hm hc' hc)
  · push Not at hex
    rwa [sum_eq_zero hex]

theorem cost_disjoint_sum (hp : 5 ≤ p.val) (hn : Nonrational x y)
    (h0 : ∀ v, 0 ≤ gridMax (atPlace p v x) (atPlace p v y))
    (h : ∀ v (f : Flag), f ∈ shortList → (f.form=1 ∨ f.form=3) → 0 < contactAt f p v x y →
      (if f.form=1 then r₁ else r₃) * contactAt f p v x y ≤
        gridMax (atPlace p v x) (atPlace p v y)) :
    r₁ * partAt 1 x y p + r₃ * partAt 3 x y p ≤
      ∑ v : PPlace E p.val, v.place.weight * gridMax (atPlace p v x) (atPlace p v y) := by
  have he : r₁ * partAt 1 x y p + r₃ * partAt 3 x y p =
      ∑ f ∈ shortList, pay r₁ r₃ f * detAt f x y p := by
    rw [partAt,partAt,mul_sum,mul_sum,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    by_cases hf : f.form=1
    · simp [pay,hf]
    · simp [pay,hf,ite_mul]
  rw [he]
  simp only [detAt,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  have hh := mul_le_mul_of_nonneg_left (cost_disjoint_local hp hn v (h0 v) (h v))
    (Place.weight_pos v.place).le
  rw [mul_sum] at hh
  exact le_trans (le_of_eq (sum_congr rfl (fun _ _ => mul_left_comm ..))) hh

end
end Global366
#check Global366.cost_disjoint_sum
#print axioms Global366.cost_det_unit
#print axioms Global366.cost_disjoint
#print axioms Global366.cost_disjoint_sum
