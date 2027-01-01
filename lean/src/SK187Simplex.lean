import SK175Selected

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- One interior test is enough. The same positive mixing fraction
works for all closed-simplex points including ties and zero entries. -/
theorem simplex187 (m : ℕ) (cap : ℝ) (hc : 0 < cap) :
    ∃ (h : Fin m → ℝ) (s : ℝ), 0 < s ∧ s < 1 ∧ StrictAnti h ∧
      (∀ i, 0 < h i ∧ h i < cap) ∧
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ cap) →
        ∃ u : Fin m → ℝ, Antitone u ∧ (∀ i, 0 ≤ u i ∧ u i ≤ cap) ∧
          h = fun i => (1-s)*u i + s*v i := by
  let s := ((m:ℝ)+2)⁻¹
  have hp : 0 < s := by unfold s; positivity
  have hs : s < 1 := inv_lt_one_of_one_lt₀ (by have : 0 ≤ (m:ℝ) := Nat.cast_nonneg _; linarith)
  have h₁ := sub_pos.mpr hs
  let h := fun i : Fin m => ((m:ℝ)-i.val) * (s*cap)
  have ht : 0 < s * cap := mul_pos hp hc
  have he : ((m:ℝ)+2)*(s*cap) = cap := by
    rw [← mul_assoc,show ((m:ℝ)+2)*s = 1 from mul_inv_cancel₀ (by positivity),one_mul]
  have hlo (i : Fin m) : s*cap ≤ h i := by
    have hn : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    exact le_mul_of_one_le_left ht.le (by linarith)
  have hhi (i : Fin m) : h i ≤ (1-s)*cap := by
    have hx : 0 ≤ (i.val:ℝ)*(s*cap) := mul_nonneg (by positivity) ht.le
    unfold h
    linarith only [hx,ht,he]
  have hstep (i j : Fin m) (hij : i < j) : h j + s*cap ≤ h i := by
    have hn : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hle := mul_le_mul_of_nonneg_right hn ht.le
    unfold h
    linarith only [hle]
  refine ⟨h,s,hp,hs,fun i j hij => by linarith only [ht,hstep i j hij],
    fun i => ⟨ht.trans_le (hlo i),by linarith only [hhi i,ht]⟩,fun v hv => ?_⟩
  let u := fun i => (h i - s*v i)/(1-s)
  have hv₁ (i) := mul_nonneg hp.le (hv i).1
  have hv₂ (i) := mul_le_mul_of_nonneg_left (hv i).2 hp.le
  refine ⟨u,fun i j hij => ?_,fun i => ⟨?_,?_⟩,funext fun i => ?_⟩
  · rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact div_le_div_of_nonneg_right (by linarith only [hstep i j hlt,hv₁ j,hv₂ i]) h₁.le
  · exact div_nonneg (sub_nonneg.mpr ((hv₂ i).trans (hlo i))) h₁.le
  · exact (div_le_iff₀ h₁).mpr (by linarith only [hv₁ i,hhi i])
  · unfold u
    rw [mul_div_cancel₀ _ h₁.ne',sub_add_cancel]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.simplex187
