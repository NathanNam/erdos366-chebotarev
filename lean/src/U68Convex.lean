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

theorem convex (h : Entry Z I D T Y q R) {s : ℝ} (hs : 0 < s) (hst : s ≤ T) :
    Joint ((s-0)/(T-0)) (R 0 0) (R 0 T) (R 0 s) := by
  have ht := hs.trans_le hst
  have hθ : (s-0)/(T-0) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ht.le),
      (div_le_one (sub_pos.mpr ht)).mpr (sub_le_sub hst le_rfl)⟩
  cases h with
  | tap q =>
    have e := extra (A := fun _ => Env.atom I D) (L := Z.series)
      (fun _ => q) 0 T ((s-0)/(T-0))
    rw [mix_secant s ht] at e
    simpa only [add_zero] using e
  | @jet E _ _ _ ι σ J n L m j b hκ hJ hn hl hm hj hb hi hu he q w hw =>
    have hp : 0 ≤ top v.resPrime n L m := by
      obtain ⟨_,_,h₁,h₂⟩ := Rho.top_value v.resPrime (L := L) (m := m) hn
      exact h₂ ▸ h₁.le
    have hzero := rect_ok (le_refl (0:ℝ)) hb
      (X := top v.resPrime n L m) (Eventually.of_forall fun _ _ => by rw [mul_zero]; exact hp)
    have hh := moving_same Z I ι σ (A := fun _ => Env.atom I D)
      (w := w) (j := j) (a := 0) (x := 0) (y := T) hθ hκ hm hn (by omega) (by omega)
      hb (by simpa only [sub_zero] using hzero)
      (by simpa only [sub_zero] using rect_ok ht.le hb he)
      (Eventually.of_forall fun _ => Env.typed_atom)
    rw [mix_secant s ht] at hh
    simpa only [sub_zero] using hh

end
end Erdos366.Product
