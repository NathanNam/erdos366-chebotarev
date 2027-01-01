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

def bare (x : Fin k → Space D Z B) : Fin k → D × D := fun n => (x n).1

theorem bare_local (a b : Plane) :
    ((layout a b D Z B).pow k).Local ((Layout.wire a b D).pow k) bare :=
  fun _ _ _ he n => (he n).1

theorem bare_value (g : D → ∀ i, Z i) (x : Fin k → Space D Z B) :
    slice label k h (standard g B K ∅) x = slice Prod.fst k h (wire D K) (bare x) := by
  have he : label ∘ x = Prod.fst ∘ bare x := rfl
  simp [slice,he,standard,tpow,tpi,bare]

/-- The fully recorded diagonal is present for every word of the type. -/
theorem slice_ne [Fintype D] (g : D → ∀ i, Z i) (s : Finset I)
    (hh : (wordsOf h).Nonempty) : slice label k h (standard g B K s) ≠ 0 := by
  obtain ⟨w,hw⟩ := hh
  let x : Fin k → Space D Z B := fun n => ((w n,w n),fun i _ => g (w n) i)
  have hc : hist (label ∘ x) = h := (Finset.mem_filter.mp hw).2
  refine Function.ne_iff.mpr ⟨x,?_⟩
  rw [slice,ite_eq_left hc,tpow_apply]
  simp [standard,x,wire]

end
end Erdos366.Rear
