import CS11Tilt
import CS11Body
namespace Erdos366.TwoCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

abbrev Family (X : Type) := ∀ L : PriceModel, Body L X

/-- A description of the actual body for every price model. Keep all
scalar taps, including the carries. The last index charges only tilted taps. -/
inductive Account {X : Type} [Finite X] (A : Env X) : Family X → ℝ → Prop where
  | zero : Account A (fun _ => 0) 0
  | floor {b : Family X} {e : ℝ} (h : Account A b e) {V : Type} (f : X → V) :
      Account A (fun L => b L + tap L 0 f) e
  | scalar {b : Family X} {e : ℝ} (h : Account A b e) {V : Type}
      {I : Sector} {f : X → V} (t : A.Typed I f) (d : ℝ) :
      Account A (fun L => b L + tap L (up d) f) e
  | sloped {b : Family X} {e : ℝ} (h : Account A b e) {V : Type}
      [Fintype V] [Nonempty V] {I : Sector} {f : X → V} (t : A.Typed I f)
      {P : Plane} {D : ℝ} (w : (I.w {0,P} - I.dot 0) * Real.log (Fintype.card V) ≤ D) :
      Account A (fun L => b L + tap L P f) (e+D)

variable {X : Type} [Finite X] {A : Env X} {b : Family X} {e : ℝ}

theorem Account.pull {W : Type} [Finite W] {C : Env W} {j : W → X}
    (h : Account A b e) (hj : C.Local A j) :
    Account C (fun L => (b L).comap j) e := by
  induction h with
  | zero => simp only [comap_zero]; exact .zero
  | floor _ f ih =>
      simp only [comap_add, comap_tap]
      exact ih.floor (f ∘ j)
  | scalar _ t d ih =>
      simp only [comap_add, comap_tap]
      exact ih.scalar (t.comp hj) d
  | sloped _ t w ih =>
      simp only [comap_add, comap_tap]
      exact ih.sloped (t.comp hj) w

theorem start_floor (A : Env X) :
    Account A (fun L => tap L 0 id) 0 := by
  simpa only [zero_add] using (Account.zero (A := A)).floor id

/-- Include arbitrary further taps on this same finite space. -/
theorem Account.join {g : Family X} {d : ℝ}
    (hb : Account A b e) (hg : Account A g d) :
    Account A (fun L => b L + g L) (e+d) := by
  induction hg with
  | zero => simpa only [add_zero]
  | floor _ f ih =>
      simp only [← add_assoc]
      exact ih.floor f
  | scalar _ t a ih =>
      simp only [← add_assoc]
      exact ih.scalar t a
  | sloped _ t w ih =>
      simp only [← add_assoc]
      exact ih.sloped t w

end
end Erdos366.TwoCuts
