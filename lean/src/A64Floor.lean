import A64Ann
import C64Frame

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.Columns

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem shift_order_iff (P Q : Probe L I X) (a : Plane) :
    Q.shift a ≤ P.shift a ↔ Q ≤ P :=
  Probe.shift_le_shift_iff

theorem pull_shift_zero (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) :
    (P.shift a).pull a f = (P.pull 0 f).shift a := by
  rw [Probe.shift_pull, zero_add]

theorem shift_order_pull (P Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) :
    (Q.shift a).pull a f ≤ (P.shift a).pull a f ↔ Q.pull 0 f ≤ P.pull 0 f := by
  rw [pull_shift_zero, pull_shift_zero, Probe.shift_le_shift_iff]

/-- Translate both the observation and the correction witness. -/
theorem shift_transfer (P : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) :
    (P.transfer f (Probe.tap 0)).shift a =
      (P.shift a).transfer f (Probe.tap a) := by
  have test (Q : Probe L I Y) :
      Q.shift a ≤ (P.transfer f (Probe.tap 0)).shift a ↔
      Q.shift a ≤ (P.shift a).transfer f (Probe.tap a) := by
    rw [Probe.shift_le_shift_iff, Probe.le_transfer_iff _ _ _ (a := 0) le_rfl,
      Probe.le_transfer_iff _ _ _ (a := a) le_rfl, Probe.shift_le_shift_iff,
      pull_shift_zero]
    have ht : (Probe.tap 0 : Probe L I X).shift a = Probe.tap a := by
      rw [Probe.shift_tap,zero_add]
    rw [← ht, Probe.shift_le_shift_iff]
  refine le_antisymm ((test _).mp le_rfl) ?_
  let G := (P.shift a).transfer f (Probe.tap a)
  have h := test (G.shift (-a))
  rw [Probe.shift_shift G, neg_add_cancel, Probe.shift_zero] at h
  exact h.mpr le_rfl

theorem has_shifted (Ω : World L) (P : Probe L I X) (a : Plane) (x : Ω.Val X) :
    Ω.Has (P.shift a) x ↔ (Ω.shift (-a)).Has P x := by
  rw [← World.has_shift (a := -a), Probe.shift_shift, add_neg_cancel, Probe.shift_zero]

/-- The same translation on each basis coordinate. -/
theorem shift_pi {D : Type} [Finite D] (P : Probe L I X) (a : Plane) :
    (Probe.pi (fun _ : D => P)).shift a = Probe.pi (fun _ : D => P.shift a) := by
  have e (Ω : World L) (x : Ω.Val (fun i => D → X i)) :
      Ω.Has ((Probe.pi (fun _ : D => P)).shift a) x ↔
      Ω.Has (Probe.pi (fun _ : D => P.shift a)) x := by
    rw [has_shifted, World.has_pi, World.has_pi]
    exact forall_congr' fun _ => (has_shifted Ω P a _).symm
  exact le_antisymm (Probe.le_iff.mpr fun Ω x => (e Ω x).mpr)
    (Probe.le_iff.mpr fun Ω x => (e Ω x).mp)
end

theorem shift_ker {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {R : Type} [CommRing R] (C : Coeff u R X) (b : R) (P : BProbe L I X) (a : Plane) :
    (C.ker b P).raw.shift a = (P.raw.shift a).transfer (C.act b) (Probe.tap a) :=
  shift_transfer P.raw a (C.act b)

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.ABC.Witt

/-- On unreduced Witt inputs the shifted block reads the window at the
new floor, with the same energy profile above that floor. -/
theorem shift_block {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} [Z.WindowLaws] {n m : ℕ} {s : Set ℝ} {x : ℝ}
    (B : Frame Z n m s) (I : Sector) (hx : x ∈ Set.Icc 0 (ceiling v.resPrime n m))
    (a : ℝ) :
    ((block B I hx).raw.shift (up a)).pull (up a) (reduce Z n) =
      Z.win I (W.shape v.resPrime.val n) a (fun r => profile v.resPrime κ m s x r + a) := by
  have he : (block B I hx).raw.pull 0 (reduce Z n) =
      Z.win I (W.shape v.resPrime.val n) 0 (profile v.resPrime κ m s x) := recover Z I (fit B hx)
  rw [pull_shift_zero, he, Z.win_shift (fit B hx).win.toRadial, zero_add]

end
end Erdos366.Action

