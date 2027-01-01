import SK492End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.PacketCosts WindowPrice Finset
open scoped BigOperators
variable {K X : Type} [Field K] [NumberField K] [Fintype X] [Nonempty X] {A : Env X}
    (sys : WindowPrice.System K) (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (t : Test K A) (a : Tap K A) (h : ℝ)
include hk

theorem limit512 (ha : a.m = 0) {D : ℝ}
    (ih : ∀ n : ℕ,
      let T := t + Test.tap {a with m := n+1} h
      ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤ D) :
    let T := t + Test.tap a h
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤ D := by
  have h₀ := tap_limit sys.C_transfer t a h ha
  have h₁ (v : FinPlace K) := tap_limit (sys.W_transfer v hk) t a h ha
  have hl := tendsto_finsetSum V (fun v _ => (h₀.sub (h₁ v)).const_mul v.place.weight)
  exact le_of_tendsto hl (Eventually.of_forall ih)

theorem grow512 [NeZero a.m] {J' T : Sector} (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I) :
    (∑ v ∈ V, v.place.weight * (sys.C.cost (t.pull Env.local_fst + Test.tap (grow a s hi) h) -
      (sys.W v κ).cost (t.pull Env.local_fst + Test.tap (grow a s hi) h))) =
    ∑ v ∈ V, v.place.weight * (sys.C.cost (t + Test.tap a h) -
      (sys.W v κ).cost (t + Test.tap a h)) := by
  refine sum_congr rfl fun v _ => ?_
  rw [grow_cost a s hi sys.C_transfer,grow_cost a s hi (sys.W_transfer v hk),add_sub_add_right_eq_sub]

omit hk [Nonempty X] in
theorem moment512 {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y} (w : Win K A) :
    (𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ ((w.pull (Env.local_fst (B:=B))).x x : K)‖^2+1)) =
    𝔼 φ : K →+* ℂ, 𝔼 x, (‖φ (w.x x : K)‖^2+1) := by
  refine expect_congr rfl fun φ _ => ?_
  exact split226 (Equiv.refl (X × Y)) (fun x => ‖φ (w.x x : K)‖^2+1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.limit512
#print axioms Erdos366.Skeleton.Neutral.grow512
#print axioms Erdos366.Skeleton.Neutral.moment512
