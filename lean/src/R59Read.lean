import R59Data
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

def leftWord (g : D → ∀ i, Z i) (i : I) (x : Fin k → Space D Z B) : Fin k → Z i :=
  fun j => g (x j).1.1 i

def rightWord (g : D → ∀ i, Z i) (i : I) (x : Fin k → Space D Z B) : Fin k → Z i :=
  fun j => g (x j).1.2 i

theorem support_eq (g : D → ∀ i, Z i) (s : Finset I) (x : Fin k → Space D Z B)
    (hx : slice label k h (standard g B K s) x ≠ 0) (j : Fin k) :
    (x j).1.1 = (x j).1.2 := by
  by_contra hn
  apply hx
  unfold slice
  split
  · rw [tpow_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [standard,wire,hn])
  rfl

theorem readable (g : D → ∀ i, Z i) (a b : Plane) (s : Finset I) (i : I) :
    Tap.Readable ((layout a b D Z B).pow k) (slice label k h (standard g B K s))
      (leftWord g i) {a,b} := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · refine ⟨leftWord g i, ?_, fun _ _ => rfl⟩
    exact fun x y he => funext fun j => congrArg (fun d => g d i) ((he j).1.1 rfl)
  refine ⟨rightWord g i, ?_, ?_⟩
  · exact fun x y he => funext fun j => congrArg (fun d => g d i) ((he j).1.2 rfl)
  intro x hx
  exact funext fun j => congrArg (fun d => g d i) (support_eq g s x hx j)

end
end Erdos366.Rear
