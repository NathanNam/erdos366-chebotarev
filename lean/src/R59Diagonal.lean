import R59Read
namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}

/-- A new block of records is read by transposing the existing coordinates. -/
def diagonal (i : I) (x : Fin k → Space D Z B) :
    (Fin k → Space D Z B) × (↥(B i) → Fin k → Z i) :=
  (x,fun j n => (x n).2 i j)

theorem diagonal_local (a b : Plane) (i : I) :
    ((layout a b D Z B).pow k).Local
      (((layout a b D Z B).pow k).prod (Tap.sites (B i) (Fin k → Z i))) (diagonal i) := by
  intro c x y he
  exact ⟨he,fun j hj => funext fun n => (he n).2 i j hj⟩

/-- No product decomposition of the allowed words is used. -/
theorem add_records (g : D → ∀ i, Z i) (s : Finset I) (i : I)
    (x : Fin k → Space D Z B) :
    slice label k h (standard g B K (insert i s)) x =
      Tap.copies (slice label k h (standard g B K s)) (leftWord g i) (B i)
        (diagonal i x) := by
  by_cases hc : ∀ j, (diagonal i x).2 j = leftWord g i (diagonal i x).1
  · rw [Tap.copies,ite_eq_left hc]
    change _ = slice label k h (standard g B K s) x
    unfold slice
    split
    · rw [tpow_apply,tpow_apply]
      refine Finset.prod_congr rfl fun n _ => ?_
      have hp : ∀ j, (x n).2 i j = g (x n).1.1 i := fun j => congrFun (hc j) n
      simp [standard,hp]
    rfl
  rw [Tap.copies,ite_eq_right hc]
  obtain ⟨j,hj⟩ := not_forall.mp hc
  obtain ⟨n,hn⟩ := Function.ne_iff.mp hj
  have hbad : ¬∀ u ∈ insert i s, ∀ t, (x n).2 u t = g (x n).1.1 u :=
    fun hu => hn (hu i (Finset.mem_insert_self i s) j)
  unfold slice
  split
  · rw [tpow_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ n) (ite_eq_right hbad)
  rfl

end
end Erdos366.Rear
