import U68Entry

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable {Y : Type} {T : ℝ} {q : D → Y} {R : Family Z I D}

/-- A semantic shift for any real a. The context on the right is supplied
with its own floor. This does not require a sign condition on a. -/
theorem entry_shift (h : Entry Z I D T Y q R)
    (W : World Z.series) (x : W.Val (fun _ => D)) (a t : ℝ)
    (hx : W.Assigns (fun _ => Env.atom I D) x)
    (hy : (W.shift (-up a)).Assigns (fun _ => Env.atom I D) x) :
    (W.shift (-up a)).Sees (R 0 t) x ↔ W.Sees (R a t) x := by
  cases h with
  | tap q =>
    simp only [World.sees_tap,hx,hy,true_and,add_zero,World.shift_at,sub_neg_eq_add,up_add]
  | @jet E _ _ _ ι σ J n L m j b hκ hJ hn hl hm hj hb hi hu he q w hw =>
    have heq := translated Z I ι σ 0 a j L m (rise 0 t b)
    rw [zero_add] at heq
    rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      and_iff_right hy,and_iff_right hx,heq]
    rw [← World.has_shift (a := up a) (W := W.shift (-up a)),World.shift_shift,
      neg_add_cancel,World.shift_zero]

/-- A nonnegative displacement from the origin adds exactly the base
tap. Any absolute floor a is represented using an origin c ≤ a. -/
theorem lift_floor {δ : Type} [Fintype δ] {Y : δ → Type}
    {q : ∀ r, D → Y r} {R : δ → Family Z I D}
    (h : ∀ r, Entry Z I D T (Y r) (q r) (R r)) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (Finset.univ.sup fun r => R r 0 t).raise a =
      Read.tap (up a) (fun _ => id) ⊔ (Finset.univ.sup fun r => R r a t) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ha,World.sees_sup,World.sees_tap,
    World.sees_finset_sup,World.sees_finset_sup,and_iff_right hx,and_iff_right hx]
  have hh : (W.shift (-up a)).Assigns (fun _ => Env.atom I D) x ↔ W.At (up a) x := by
    rw [World.assigns_atom,World.shift_typed,World.shift_at,zero_sub,neg_neg,
      and_iff_right (World.assigns_atom.mp hx).1]
  constructor
  · rintro ⟨hy,hr⟩
    exact ⟨hh.mp hy,fun r hr' => (entry_shift (h r) W x a t hx hy).mp (hr r hr')⟩
  · rintro ⟨hy,hr⟩
    exact ⟨hh.mpr hy,fun r hr' => (entry_shift (h r) W x a t hx (hh.mpr hy)).mpr (hr r hr')⟩

end
end Erdos366.Product
