import C5Ord

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}

def record (F : A → K) (f : A → D) : A × D → K :=
  fun x => if x.2 = f x.1 then F x.1 else 0

def loc (L : Layout Plane A) (b : Plane) (D : Type) : Layout Plane (A × D) :=
  L.prod (Layout.atom b D)

def cost [Finite A] [Finite D] (P : Functional circleWidth v) (L : Layout Plane A)
    (F : A → K) (f : A → D) (b : Plane) : WithBot ℝ :=
  P.val (loc L b D) (record F f)

theorem record_ne {F : A → K} (hF : F ≠ 0) (f : A → D) : record F f ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hF
  intro h
  apply hx
  simpa [record] using congrFun h (x, f x)

end
end Erdos366.Prices.Mixing
