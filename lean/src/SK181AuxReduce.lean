import SK181AuxTag
import CV11Reduce

/- Signed window prices. Adapted from WindowPrice/Frame.lean and costs711/CV11Reduce.lean.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Frame
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
variable {K : Type} [Field K] [NumberField K] (F : Frame K)
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {E : Env Y}

def Pf181 (t : Test K A) : Prop :=
  ∀ {κ : ℝ}, 0 < κ → ∀ {s : Finset (FinPlace K)}, t.Covered s →
    ∑ v ∈ s, v.place.weight * (F.C.cost t - (F.W v κ).cost t) ≤
      F.C.cost (t.discount181 κ) - F.C.cost t + κ * t.fee181

omit [NumberField K] [Finite X] [Nonempty X] in
private lemma discount_zero181 (t : Test K A) : t.discount181 0 = t := by
  induction t using Test.induct <;> simp_all

lemma ok_limit181 (t : Test K A) (t' : ℕ → Test K E)
    (h : ∀ n, F.Pf181 (t' n)) (τ : ℝ)
    (hcov : ∀ n s, t.Covered s → (t' n).Covered s)
    (hfee : ∀ n, (t' n).fee181 = t.fee181)
    (lim : ∀ {b : TestPrice K} {v κ}, b.At v κ → ∀ (d : ℝ) {g : ℝ}, 0 < g →
      Tendsto (fun n => b.cost (((t' n).discount181 d).scale g)) atTop
        (𝓝 (b.cost ((t.discount181 d).scale g) + g * τ))) :
    F.Pf181 t := by
  have price {b : TestPrice K} {v κ} (hb : b.At v κ) :
      Tendsto (fun n => b.cost (t' n)) atTop (𝓝 (b.cost t + τ)) := by
    simpa [discount_zero181] using lim hb 0 one_pos

  intro κ hk s ht
  have lhs := tendsto_finsetSum s fun v _ =>
    ((price F.cold).sub (price (F.warm v hk))).const_mul v.place.weight
  have hx := lim F.cold κ one_pos
  simp only [one_mul, Test.scale_one] at hx
  simpa using le_of_tendsto_of_tendsto' lhs
    ((hx.sub (price F.cold)).add_const (κ * t.fee181)) fun n => by
      rw [← hfee n]
      exact h n hk (hcov n s ht)
end OAI.NumberTheory.Beal.WindowPrice.Frame

namespace Erdos366.Skeleton.Neutral
open Erdos366.PacketCosts
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}

section Pull
variable {Y : Type} {E : Env Y} (t : Test K A)

omit [NumberField K] in
theorem discount_pull181 {f} (hf : E.Local A f) (d : ℝ) :
    (t.pull hf).discount181 d = (t.discount181 d).pull hf := by
  induction t using Test.induct2 <;> simp_all [Win.shift181]

variable [Finite X] [Finite Y] [Nonempty Y]

lemma rms_left181 (w : Win K A) :
    (w.pull (Env.local_fst (B := E))).rms181 = w.rms181 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by ext; simp
  simp only [Win.rms181, hu, Finset.expect_product]
  simp [Win.shift181]

lemma fee_left181 :
    (t.pull (Env.local_fst (B := E))).fee181 = t.fee181 := by
  induction t using Test.induct2 <;> simp_all [rms_left181]

end Pull

section Steps

variable [Profiles] [Finite X] [Nonempty X] (F : Frame K)

lemma ok_grow181 (t : Test K A) (a : Tap K A) (h : ℝ) [NeZero a.m]
    {J' T : Sector} (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    (ih : F.Pf181 (t.pull Env.local_fst + Test.tap (grow a s hi) h)) :
    F.Pf181 (t + Test.tap a h) := by
  refine F.ok_limit181 _ _ (fun _ => ih)
    (T.mass * max h 0 * Real.log (Nat.card (ModO K a.m))) ?_ ?_ ?_
  · simp [Test.Covered, all_pull]
  · simp [fee_left181]
  · intro b _ _ hb d g hg
    apply tendsto_const_nhds.congr'
    refine .of_forall fun _ => ?_
    simp only [map_add, Test.tap, Test.discount_run181, Cmd.discount181,
      mul_zero, sub_zero, Test.scale_run, discount_pull181, ← Test.pull_scale]
    rw [grow_cost a s hi hb]
    have e : g * max h 0 = max (g*h) 0 := by
      rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
    rw [← e]
    ring

lemma ok_exact181 (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0)
    (ih : ∀ n : ℕ, F.Pf181 (t + Test.tap {a with m := n+1} h)) :
    F.Pf181 (t + Test.tap a h) := by
  refine F.ok_limit181 _ _ ih 0 (by simp) (by simp) ?_
  intro b _ _ hb d g _
  simp only [map_add, Test.tap, Test.discount_run181, Cmd.discount181,
    mul_zero, sub_zero, Test.scale_run, add_zero]
  exact tap_limit hb _ a _ ha

end Steps

/-- It suffices to check literal tests. -/
theorem reduce_frame181 [Profiles] (F : Frame K)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test K A), t.Literal → F.Pf181 t) :
    ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A), F.Pf181 t := by
  intro X _ _ A t
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact h t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · refine ok_exact181 F t' a d ha (fun m => ih _ ?_ _ rfl)
      simp [← he, fuel_run, weight, ha]
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      refine ok_grow181 F t' a d s hi (ih _ ?_ _ rfl)
      simpa [← he, fuel_run, weight, fuel_pull, grow] using hg

end Erdos366.Skeleton.Neutral
end

#print axioms OAI.NumberTheory.Beal.WindowPrice.Frame.Pf181
#print axioms OAI.NumberTheory.Beal.WindowPrice.Frame.ok_limit181
#print axioms Erdos366.Skeleton.Neutral.discount_pull181
#print axioms Erdos366.Skeleton.Neutral.rms_left181
#print axioms Erdos366.Skeleton.Neutral.fee_left181
#print axioms Erdos366.Skeleton.Neutral.ok_grow181
#print axioms Erdos366.Skeleton.Neutral.ok_exact181
#print axioms Erdos366.Skeleton.Neutral.reduce_frame181
