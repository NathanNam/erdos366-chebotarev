import M4One

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}

variable [AddCommGroup D]

/-- The inequality even allows zero factors. In particular it holds
at initial cutoffs whose price is bottom. -/
theorem finite_left [Finite A] [Finite B] [Finite D]
    (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) (F : A → K) (G : B → K)
    (f : A → D) {g : B → D} {a : Plane} (hg : M.At a g) (b : Plane) :
    cost P (L.prod M) (tmul F G) (fun z => f z.1) b ≤
      cost P (L.prod M) (tmul F G) (fun z => f z.1 + g z.2) b := by
  by_cases hn : tmul F G = 0
  · have h (k : A × B → D) : record (tmul F G) k = 0 := by
      rw [hn]
      ext
      simp [record]
    rw [cost, P.zero.mpr (h _)]
    exact bot_le
  have hF : F ≠ 0 := fun e => hn (by ext; simp [e,tmul_apply])
  have hG : G ≠ 0 := fun e => hn (by ext; simp [e,tmul_apply])
  exact one_side hv P L M hF hG f hg b

theorem finite_right [Finite A] [Finite B] [Finite D]
    (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) (F : A → K) (G : B → K)
    {f : A → D} {a : Plane} (hf : L.At a f) (g : B → D) (b : Plane) :
    cost P (L.prod M) (tmul F G) (fun z => g z.2) b ≤
      cost P (L.prod M) (tmul F G) (fun z => f z.1 + g z.2) b := by
  rw [cost_comm hv, cost_comm hv P L M F G (fun z => f z.1 + g z.2)]
  simpa only [add_comm] using finite_left hv P M L G F g hf b

/-- Arbitrary admissible truncation schedules, compared at every cutoff. -/
theorem mixed_cost [Fintype D] (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    {C : Cuts A} {E : Cuts B} (hc : C.Mass) (he : E.Mass)
    {F : A → K} {G : B → K} (hF : C.Decay v F) (hG : E.Decay v G)
    {f : A → D} {g : B → D} {a d : Plane}
    (hf : C.full.At a f) (hg : E.full.At d g) (b : Plane) :
    tapValue P (C.prod E) (tmul F G) (fun z => f z.1) b ≤
      tapValue P (C.prod E) (tmul F G) (fun z => f z.1 + g z.2) b ∧
    tapValue P (C.prod E) (tmul F G) (fun z => g z.2) b ≤
      tapValue P (C.prod E) (tmul F G) (fun z => f z.1 + g z.2) b := by
  constructor
  · apply tapValue_le hv P (hc.prod he) (hF.mul hG)
    intro n
    exact finite_left hv P (C.lay n) (E.lay n) (F ∘ C.inc n) (G ∘ E.inc n)
      (f ∘ C.inc n) (cut_at hg n) b
  · apply tapValue_le hv P (hc.prod he) (hF.mul hG)
    intro n
    exact finite_right hv P (C.lay n) (E.lay n) (F ∘ C.inc n) (G ∘ E.inc n)
      (cut_at hf n) (g ∘ E.inc n) b

end
end Erdos366.Prices.Mixing
