import ACRules
import ACFactor
/-! Apply a finite product of site factors by diagonal maps at individual points. -/
namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {K X Y : Type} [Field K] {W : Finset Plane → ℝ} {v : AbsoluteValue K ℝ}
namespace Functional
variable (P : Functional W v)

variable [Finite X] [Nonempty X]
theorem diagonal (L : Layout Plane X) (a : Plane) (T g : X → K)
    (hg : L.At a g) (hi : ∀ x, v (g x) ≤ 1) :
    P.val L (fun x => T x * g x) ≤ P.val L T := by
  obtain ⟨I,Z,_,_,_,R,e,_,ha,hl⟩ := L.exists_split a
  let z₀ := (e (Classical.arbitrary X)).2
  have : Nonempty Z := ⟨z₀⟩
  let := Fintype.ofFinite I
  let b (i : I) := g (e.symm (i,z₀))
  let F := T ∘ e.symm
  let U (x : I × Z) := F x * b x.1
  have he (x : X) : T x * g x = U (e x) := by
    dsimp [U,F,b]
    rw [e.symm_apply_apply]
    congr 1
    apply hg
    rw [hl]
    change (a = a → (e x).1 = (e (e.symm ((e x).1,z₀))).1) ∧
      R.rel a (e x).2 (e (e.symm ((e x).1,z₀))).2
    rw [e.apply_symm_apply]
    exact ⟨fun _ => rfl,R.rel_of_notMem ha _ _⟩
  rw [P.reindex _ _ e hl _ U he, P.reindex _ _ e hl T F (fun x => by simp [F])]
  refine P.point a R (fun i j => if i = j then b j else 0) ?_ F U ?_
  · intro i j
    split
    · exact hi _
    · simp
  · intro j z
    simp [U]

theorem local_product (L : Layout Plane X) (T : X → K) (g : Plane → X → K)
    (hg : ∀ a, L.At a (g a)) (s : Finset Plane)
    (hi : ∀ a ∈ s, ∀ x, v (g a x) ≤ 1) :
    P.val L (fun x => T x * ∏ i ∈ s, g i x) ≤ P.val L T := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := P.diagonal L a (fun x => T x * ∏ i ∈ s, g i x) (g a)
      (hg a) (hi a (Finset.mem_insert_self ..))
    simp only [Finset.prod_insert ha]
    simpa only [mul_assoc, mul_comm (g a _)] using
      h.trans (ih fun i h => hi _ (Finset.mem_insert_of_mem h))

theorem pure_mul (L : Layout Plane X) (T f : X → K)
    (h : L.Pure f) (hi : ∀ x, v (f x) ≤ 1) :
    P.val L (fun x => T x * f x) ≤ P.val L T := by
  let s := insert (0 : Plane) L.finite_supp.toFinset
  obtain ⟨g,hg,hv,he⟩ := integral_factors v L f h hi s (by simp [s])
    (fun x hx => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx))
  simp only [he]
  exact P.local_product L T g hg s hv
end Functional

end
end Erdos366.Prices
