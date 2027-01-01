import U68Request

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

variable {Y : Type} {T : ℝ} {q : D → Y} {Q : ℝ → Read Z.series (fun _ => Env.atom I D)} {s : ℝ}

/-- A semantic shift for any real a. The context on the right is supplied
with its own floor. This does not require a sign condition on a. -/
theorem request_shift (h : Request Z I D T Y q Q s)
    (W : World Z.series) (x : W.Val (fun _ => D)) (a : ℝ)
    (hx : W.Assigns (fun _ => Env.atom I D) x)
    (hy : (W.shift (-up a)).Assigns (fun _ => Env.atom I D) x) :
    (W.shift (-up a)).Sees (Q 0) x ↔ W.Sees (Q a) x := by
  cases h with
  | tap q hs hst =>
    simp only [World.sees_tap,hx,hy,true_and,add_zero,World.shift_at,sub_neg_eq_add,up_add]
  | @jet E _ _ _ ι σ J n L m j b hκ hJ hn hl hm hj hb hi hu he q w hw β S o F ho hf hs hd =>
    rw [World.sees_finset_sup,World.sees_finset_sup,and_iff_right hy,and_iff_right hx]
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    have heq := translated Z I ι σ 0 a (o i) L m (F i)
    rw [zero_add] at heq
    rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      and_iff_right hy,and_iff_right hx,heq]
    rw [← World.has_shift (a := up a) (W := W.shift (-up a)),World.shift_shift,
      neg_add_cancel,World.shift_zero]

/-- A nonnegative displacement from the origin adds exactly the base
tap. Any absolute floor a is represented using an origin c ≤ a. -/
theorem request_floor {δ : Type} [Fintype δ] {Y : δ → Type}
    {q : ∀ r, D → Y r} {Q : δ → ℝ → Read Z.series (fun _ => Env.atom I D)} {s : δ → ℝ}
    (h : ∀ r, Request Z I D T (Y r) (q r) (Q r) (s r)) {a : ℝ} (ha : 0 ≤ a) :
    (Finset.univ.sup fun r => Q r 0).raise a =
      Read.tap (up a) (fun _ => id) ⊔ (Finset.univ.sup fun r => Q r a) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ha,World.sees_sup,World.sees_tap,
    World.sees_finset_sup,World.sees_finset_sup,and_iff_right hx,and_iff_right hx]
  have hh : (W.shift (-up a)).Assigns (fun _ => Env.atom I D) x ↔ W.At (up a) x := by
    rw [World.assigns_atom,World.shift_typed,World.shift_at,zero_sub,neg_neg,
      and_iff_right (World.assigns_atom.mp hx).1]
  constructor
  · rintro ⟨hy,hr⟩
    exact ⟨hh.mp hy,fun r hr' => (request_shift (h r) W x a hx hy).mp (hr r hr')⟩
  · rintro ⟨hy,hr⟩
    exact ⟨hh.mpr hy,fun r hr' => (request_shift (h r) W x a hx (hh.mpr hy)).mpr (hr r hr')⟩

end
end Erdos366.Product
