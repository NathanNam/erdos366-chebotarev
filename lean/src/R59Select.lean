import R59Actual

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
variable {X Y : Type}

theorem selector [Fintype D] [Nonempty D] [Fintype X] [Fintype Y]
    (P : PlanePrice v) (L : Layout Plane X) (N : Layout Plane Y)
    {S : D → X → K} {T : D → Y → K} (hs : separated S) (ht : separated T) :
    ∃ (M : X × Y → K) (u : D → X), M ≠ 0 ∧ Body.Selects u S T M := by
  have h1 : Body.Terms (Cone.finiteCut L) v S :=
    ⟨fun d => Cone.finite_decay L (S d),hs.1,hs.2⟩
  have h2 : Body.Terms (Cone.finiteCut N) v T :=
    ⟨fun d => Cone.finite_decay N (T d),ht.1,ht.2⟩
  obtain ⟨M,hn,_,u,hm⟩ := Body.make_converter P.ultra h1 h2
  exact ⟨M,u,hn,hm⟩

theorem attached_ne {A : Type} [Zero A] [Nonempty D] (g : D → ∀ i, Z i)
    (B : I → Finset Plane) {S : D → X → A} (hs : separated S) : attach g B S ≠ 0 := by
  let d := Classical.arbitrary D
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (hs.1 d)
  refine Function.ne_iff.mpr ⟨((d,x),fun i _ => g d i),?_⟩
  simpa [attach] using hx

theorem attached_readable (a : Plane) (L : Layout Plane X) (D : Type) (Z : I → Type)
    (B : I → Finset Plane) : (arrange a L D Z B).At a read :=
  fun _ _ he => he.1.1 rfl

end
end Erdos366.Rear
