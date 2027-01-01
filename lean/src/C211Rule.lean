import C211SpecDef

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus

variable {K A X ν I : Type} [Field K] [Field A]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A}
variable {n D : ℕ} {d : ν →₀ ℕ} {w : ν → ℝ} {s : Finset Plane}
variable {t C δ M : ℝ} {c : I → ℝ} {u : I → Option ν → ℝ}

def pad (w : ν → ℝ) : Option ν → ℝ := fun o => o.elim 0 w

theorem wt_extend (d : ν →₀ ℕ) (b : ℕ) (r : Option ν → ℝ) :
    wt (extend d b) r = b * r none + wt d (r ∘ some) := by
  change (extend d b).sum (fun j k => (k : ℝ) * r j) = _
  rw [Finsupp.sum_option_index _ _ (by simp) (by intros; simp [add_mul])]
  have eq : (extend d b).some = d := by ext; simp [extend]
  rw [eq, extend_none]
  rfl

theorem wt_pad (d : ν →₀ ℕ) (b : ℕ) (w : ν → ℝ) :
    wt (extend d b) (pad w) = wt d w := by
  rw [wt_extend]
  change (b : ℝ) * 0 + wt d w = _
  rw [mul_zero,zero_add]

/-- The strict survival test includes every state, even ones of mass zero. -/
def keep (d : ν →₀ ℕ) (n : ℕ) (C δ : ℝ) (c : I → ℝ)
    (u : I → Option ν → ℝ) (b : ℕ) : Prop :=
  ∀ j, C - δ < c j + wt (extend d b) (u j) / n

def removed (d : ν →₀ ℕ) (n D : ℕ) (C δ : ℝ) (c : I → ℝ)
    (u : I → Option ν → ℝ) : Finset ℕ :=
  (Finset.range (n*D+1)).filter fun b => ¬ keep d n C δ c u b


end
end Erdos366.Prices.Cut
