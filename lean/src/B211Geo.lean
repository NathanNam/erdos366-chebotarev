import C211Tail
import A212Clear

namespace Erdos366.Prices.Other

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws Erdos366.Prices.Approx
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {A K X : Type} [Field A] [Field K] [Finite X]
variable {G : Functional circleWidth (trivAV A)}
variable {L : Layout Plane X} {s : Finset Plane}

/-- An ordinary sum over the original tensor and one term per place.
The price is geometric, so a nonzero multiplier leaves a correction's
price unchanged. Zero terms are excluded by the maximizing witness. -/
theorem correction_witness (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (i : K →+* A) (B : Finset (Place K)) (c : Place K → K)
    (V : X → K) (Y : Place K → X → K) (h : corrected B c V Y ≠ 0) :
    let q := fun T : X → K => (planar G (trivAV_ultra A)).real L (i ∘ T)
    let E := circleWidth s * Real.log (B.card + 1 : ℝ)
    (V ≠ 0 ∧ q (corrected B c V Y) ≤ q V + E) ∨
      ∃ v ∈ B, Y v ≠ 0 ∧ q (corrected B c V Y) ≤ q (Y v) + E := by
  let T : Option B → X → A := fun o => o.elim (i ∘ V)
    (fun v => (-i (c v)) • (i ∘ Y v))
  have he : (∑ j, T j) = i ∘ corrected B c V Y := by
    rw [Fintype.sum_option]
    change (i ∘ V) + (∑ v : B, (-i (c v)) • (i ∘ Y v)) = _
    have hev : (∑ v : B, (-i (c v)) • (i ∘ Y v)) =
        ∑ v ∈ B, (-i (c v)) • (i ∘ Y v) :=
      Finset.sum_attach B (fun v => (-i (c v)) • (i ∘ Y v))
    rw [hev]
    funext x
    simp [corrected, Finset.sum_apply, map_sum, sub_eq_add_neg, Finset.sum_neg_distrib]
  let P := G.toPrice (trivAV_ultra A) circleWidth_nonneg circleWidth_singleton
  obtain ⟨j,hj,hb⟩ := P.exists_term_real hs hL (T := T)
    (by rw [he]; exact Cut.embed_ne i h)
  rw [he, Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one] at hb
  cases j with
  | none =>
    refine Or.inl ⟨?_,hb⟩
    intro e
    apply hj
    funext x
    simp [T,e]
  | some v =>
    let Q := planar G (trivAV_ultra A)
    have hc : -i (c v) ≠ 0 := fun e => hj (by simp only [T,Option.elim_some,e,zero_smul])
    have ht : i ∘ Y v ≠ 0 := fun e => hj (by simp only [T,Option.elim_some,e,smul_zero])
    have hy : Y v ≠ 0 := fun e => ht (by funext x; simp [e])
    change Q.real L (i ∘ corrected B c V Y) ≤
      Q.real L ((-i (c v)) • (i ∘ Y v)) + _ at hb
    rw [real_smul _ _ hc ht,trivAV_eq_one hc,Real.log_one,zero_add] at hb
    exact Or.inr ⟨v,v.property,hy,hb⟩

/-- Prices 1596–1604, with an explicit finite-power loss in both directions.
All coefficients are allowed. The strict reserve prevents cancellation of V. -/
theorem corrected_price (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (i : K →+* A) (B : Finset (Place K)) (c : Place K → K)
    (V : X → K) (Y : Place K → X → K) (hV : V ≠ 0)
    {r : ℝ} (hr : circleWidth s * Real.log (B.card + 1 : ℝ) < r)
    (hl : ∀ v ∈ B, Y v ≠ 0 → (planar G (trivAV_ultra A)).real L (i ∘ Y v) + r <
      (planar G (trivAV_ultra A)).real L (i ∘ V)) :
    corrected B c V Y ≠ 0 ∧
    |(planar G (trivAV_ultra A)).real L (i ∘ corrected B c V Y) -
      (planar G (trivAV_ultra A)).real L (i ∘ V)| ≤
        circleWidth s * Real.log (B.card + 1 : ℝ) := by
  let q := fun T : X → K => (planar G (trivAV_ultra A)).real L (i ∘ T)
  let E := circleWidth s * Real.log (B.card + 1 : ℝ)
  have he : 0 ≤ E := mul_nonneg (circleWidth_nonneg s)
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hsmall (v) (hv : v ∈ B) (hy : Y v ≠ 0) : q (Y v) + E < q V :=
    (add_lt_add_right hr _).trans (hl v hv hy)
  have hi : corrected B (-c) (corrected B c V Y) Y = V := by
    simp [corrected, Finset.sum_neg_distrib]
  have hw := correction_witness (G := G) hs hL i B (-c) (corrected B c V Y) Y
    (by rw [hi]; exact hV)
  rw [hi] at hw
  rcases hw with ⟨hne,hlo⟩ | ⟨v,hv,hy,hb⟩
  · have hu : q (corrected B c V Y) ≤ q V + E := by
      rcases correction_witness (G := G) hs hL i B c V Y hne with ⟨_,hc⟩ | ⟨v,hv,hy,hb⟩
      · exact hc
      · exact hb.trans ((hsmall v hv hy).le.trans (le_add_of_nonneg_right he))
    exact ⟨hne,abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hu,sub_le_iff_le_add'.mpr hlo⟩⟩
  exact False.elim ((hsmall v hv hy).not_ge hb)

end
end Erdos366.Prices.Other
