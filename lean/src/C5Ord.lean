import C5Data

namespace Erdos366.Prices.Cone
open Erdos366.Prices.Body OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K I D A B Z : Type} [Field K] {v : AbsoluteValue K ℝ}

def finiteCut [Fintype A] (L : Layout Plane A) : Cuts A where
  full := L
  Box _ := A
  ft _ := inferInstance
  lay _ := L
  inc _ := id
  rel _ _ _ _ := Iff.rfl
  cover x := Eventually.of_forall (fun _ => ⟨x, rfl⟩)
  sites := L.finite_supp.toFinset
  contains _ := by rw [Set.Finite.coe_toFinset]
  size _ := 0
  nn _ := le_rfl

theorem finite_mass [Fintype A] (L : Layout Plane A) : (finiteCut L).Mass := by
  intro t _
  refine ⟨Fintype.card A + 1, by positivity, fun n => ?_⟩
  change (∑ _ : A, Real.exp (0 * -t)) ≤ _
  simp

theorem finite_decay [Fintype A] (L : Layout Plane A) (U : A → K) :
    (finiteCut L).Decay v U := by
  refine ⟨1,one_pos,∑ i, v (U i),fun x => ?_⟩
  change v (U x) ≤ Real.exp ((∑ i, v (U i)) - 1 * 0)
  rw [mul_zero, sub_zero]
  exact ((Finset.single_le_sum (f := fun i => v (U i))
    (fun _ _ => apply_nonneg _ _) (Finset.mem_univ x)).trans
    (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

theorem finite_price [Fintype A] [Fintype B] (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) (T : A × B → K) :
    ordinary P ((finiteCut L).prod (finiteCut M)) T = P.val (L.prod M) T := by
  change sSup (Set.range (fun _ : ℕ => P.val (L.prod M) T)) = _
  rw [Set.range_const, csSup_singleton]

variable [Fintype D] [Nonempty D] {C : Cuts A} {S : D → A → K}

theorem total_nz (hs : Terms C v S) {V : D → B → K} (hn : ∀ d, V d ≠ 0) :
    single S V ≠ 0 := by
  let d := Classical.arbitrary D
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (hs.nz d)
  obtain ⟨y,hy⟩ := Function.ne_iff.mp (hn d)
  intro h
  have hxy := congrFun h (x,y)
  simp only [single,Pi.zero_apply] at hxy hx hy
  rw [Finset.sum_eq_single d] at hxy
  · exact mul_ne_zero hx hy hxy
  · intro e _ he
    have hz : S e x = 0 := by
      by_contra hne
      exact he (hs.sep e d x hne hx)
    rw [hz,zero_mul]
  · simp

variable [Fintype I] (X J : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]

theorem standard_terms (u : Plane) :
    Terms (finiteCut (Layout.atom u (∀ i, X i))) v (standard X) := by
  refine of_taps (fun _ => finite_decay _ _) ?_ id id Function.injective_id ?_
  · intro d h
    simpa [standard] using congrFun h d
  · intro d x h
    by_contra he
    exact h (ite_eq_right he)

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)] in
theorem backs_nz (d : ∀ i, X i) : (backs X J d : (∀ i, J i → X i) → K) ≠ 0 := by
  intro h
  simpa [backs] using congrFun h (fun i _ => d i)

def raw (P : Functional circleWidth v) (C : Cuts A) (S : (∀ i, X i) → A → K)
    (z : ∀ i, J i → Plane) : ℝ :=
  (ordinary P (C.prod (finiteCut (rearLayout X J z))) (single S (backs X J))).unbotD 0

variable [∀ i, Nonempty (X i)]

theorem raw_spec (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (hc : C.Mass) {U : (∀ i, X i) → A → K} (hs : Terms C v U) (z : ∀ i, J i → Plane) :
    (↑(raw X J P C U z) : WithBot ℝ) =
      ordinary P (C.prod (finiteCut (rearLayout X J z))) (single U (backs X J)) := by
  obtain ⟨r,hr⟩ := finite_of_nonzero hv P (hc.prod (finite_mass (rearLayout X J z)))
    (single_decay hv hs.regular (fun _ => finite_decay _ _)) (total_nz hs (backs_nz X J))
  unfold raw
  rw [← hr, WithBot.unbotD_coe]

end
end Erdos366.Prices.Cone
