import ACDiagonal
import ACSum
import ACWidthAll

/-! From the three rules in Prices to the library's pure-kernel model. -/
namespace Erdos366.Prices
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {K X Y : Type} [Field K] {W : Finset Plane → ℝ} {v : AbsoluteValue K ℝ}
namespace Functional
variable (P : Functional W v)

theorem kernel [Fintype X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
    {T : X → K} {U : Y → K} {f : X × Y → K} (hf : (L.prod M).Pure f)
    (hi : ∀ z, v (f z) ≤ 1) (hu : ∀ y, U y = ∑ x, T x * f (x,y)) :
    P.val M U ≤ P.val L T := by
  cases isEmpty_or_nonempty Y with
  | inl =>
    rw [P.zero.mpr (funext fun y => isEmptyElim y)]
    exact bot_le
  | inr =>
    cases isEmpty_or_nonempty X with
    | inl =>
      have h : U = 0 := funext fun y => by simpa using hu y
      rw [P.zero.mpr h]
      exact bot_le
    | inr =>
      let := Fintype.ofFinite Y
      let A (x : X × Y) := T x.1
      have he : L.prod M = (M.prod L).comap (Equiv.prodComm X Y) := by
        ext; exact and_comm
      have ha : P.val (L.prod M) A ≤ P.val L T := by
        rw [P.reindex _ _ _ he A (fun z => T z.2) (fun _ => rfl)]
        exact (P.add_drop M L _ (fun _ h => M.finite_supp.mem_toFinset.mpr h)).1 T
      rw [funext hu]
      exact ((P.add_drop L M _ (fun _ h => L.finite_supp.mem_toFinset.mpr h)).2
        (fun z => A z * f z)).trans ((P.pure_mul _ A _ hf hi).trans ha)

theorem tensor_all [Finite X] [Finite Y] (L : Layout Plane X) (M : Layout Plane Y)
    (T : X → K) (U : Y → K) :
    P.val (L.prod M) (tmul T U) = P.val L T + P.val M U := by
  cases isEmpty_or_nonempty X with
  | inl =>
    have t : T = 0 := funext fun x => isEmptyElim x
    have h : tmul T U = 0 := funext fun z => isEmptyElim z.1
    rw [P.zero.mpr t, P.zero.mpr h, WithBot.bot_add]
  | inr =>
    cases isEmpty_or_nonempty Y with
    | inl =>
      have u : U = 0 := funext fun y => isEmptyElim y
      have h : tmul T U = 0 := funext fun z => isEmptyElim z.2
      rw [P.zero.mpr u, P.zero.mpr h, WithBot.add_bot]
    | inr => exact P.tensor L M T U

theorem scalar_all [Finite X] (L : Layout Plane X) (c : K) (T : X → K) :
    P.val L (c • T) = logBot (v c) + P.val L T := by
  cases isEmpty_or_nonempty X with
  | inl =>
    have t : T = 0 := funext fun x => isEmptyElim x
    rw [t, smul_zero, P.zero.mpr rfl, WithBot.add_bot]
  | inr => exact P.scalar_mul L c T

theorem direct {I : Type} [Finite X] [Fintype I] {s : Finset Plane} {L : Layout Plane X}
    {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    P.val L (∑ i, T i) = soft (W s) (fun i => P.val L (T i)) := by
  cases isEmpty_or_nonempty I with
  | inl => simp [P.zero]
  | inr =>
    cases isEmpty_or_nonempty X with
    | inl =>
      have tz (A : X → K) : P.val L A = ⊥ := P.zero.mpr (funext fun x => isEmptyElim x)
      simp only [tz, soft_bot]
    | inr => exact P.blocks s L T hs hL (blocks_of_disjoint hT)

/-- No continuity, convexity, joint contraction, or scaling law is postulated. -/
def toPrice (P : Functional W v) (hv : IsNonarchimedean v) (hn : ∀ s, 0 ≤ W s) (hs : ∀ a, W {a} = 0) :
    Price W v where
  val := P.val
  ultra := hv
  val_eq_bot := P.zero
  val_tmul := P.tensor_all
  val_smul := P.scalar_all
  mono_kernel := P.kernel
  width_nonneg s _ := hn s
  width_singleton := hs
  direct := P.direct

end Functional

end
end Erdos366.Prices
