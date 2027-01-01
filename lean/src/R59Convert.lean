import R59Contract

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane}

variable {X Y : Type} {k : ℕ} {S : D → X → K} {T : D → Y → K}
variable {M : X × Y → K} {u : D → X}
variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [Fintype X] [Fintype Y]

theorem convert_one (P : PlanePrice v) (a : Plane) (L : Layout Plane X) (N : Layout Plane Y)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) (hm : Body.Selects u S T M) :
    P.val (arrange a N D Z B) (attach g B T) ≤
      P.val (arrange a L D Z B) (attach g B S) + P.val (L.prod N) M := by
  rw [← P.val_tmul]
  refine P.val_le_of_pull_contract L
    (fun z => (replaceBody z.1 z.2, (z.2,z.1.1.2))) (fun _ => 1)
    (fun _ _ _ he => ⟨⟨⟨he.1.1.1,he.2⟩,he.1.2⟩,he.2,he.1.1.2⟩)
    (Layout.pure_const _ 1) (by simp) (fun y => ?_)
  simp only [tmul_apply,mul_one,term_conversion g B hm]
  simp

theorem convert_word (P : PlanePrice v) (a : Plane) (L : Layout Plane X) (N : Layout Plane Y)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) (hm : Body.Selects u S T M)
    (h : D → Fin (k+1)) :
    P.val ((arrange a N D Z B).pow k) (slice read k h (attach g B T)) ≤
      P.val ((arrange a L D Z B).pow k) (slice read k h (attach g B S)) +
      k • P.val (L.prod N) M := by
  rw [← P.val_tpow,← P.val_tmul]
  refine P.val_le_of_pull_contract (L.pow k)
    (fun z => ((fun j => replaceBody (z.1 j) (z.2 j)), fun j => (z.2 j,(z.1 j).1.2)))
    (fun _ => 1)
    (fun _ _ _ he => ⟨fun j => ⟨⟨(he.1 j).1.1,he.2 j⟩,(he.1 j).2⟩,
      fun j => ⟨he.2 j,(he.1 j).1.2⟩⟩)
    (Layout.pure_const _ 1) (by simp) (fun y => ?_)
  simp only [tmul_apply,mul_one,word_conversion g B hm h]
  simp

end
end Erdos366.Rear
