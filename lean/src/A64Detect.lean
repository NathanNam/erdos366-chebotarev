import A64Peel
import A64Map
import A64Ann
import C64End

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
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

variable {E : Type} [Field E] [NumberField E] {n k m : ℕ} {s : Set ℝ}
variable {Z} (B : Frame Z (k+1) m s) {w : Tilt v.resPrime}

theorem detect (I : Sector) (hb : 0 < width s)
    (hx : nu v.resPrime w ∈ Icc 0 (ceiling v.resPrime (k+1) m))
    (a : Tilt v.resPrime) (ha : a ≠ 0) (hy : nu v.resPrime a < nu v.resPrime w) :
    (p : (prism v.resPrime).A)^k * L62.bracket v.resPrime a ∉
      ann (chooseRep (ordinary Z (k+1) m)) (block B I hx) := by
  intro h
  let φ := ordinary Z (k+1) m
  let C := chooseRep φ
  let P := block B I hx
  have e : C.star ((p : (prism v.resPrime).A)^k * L62.bracket v.resPrime a) P = ⊥ := h
  have he : φ ((p : (prism v.resPrime).A)^k) =
      GermRing.mk _ (fun j => (p:T Z (k+1) j)^k) := by
    rw [map_pow,map_natCast,← map_natCast (GermRing.mk (X := T Z (k+1)) Z.U.toFilter),← map_pow]
    rfl
  rw [mul_comm,C.star_mul] at e
  have ht : C.star (L62.bracket v.resPrime a) P =
      block B I (remaining hx hy.le (height_nonneg _ _)) :=
    (star_of_eq φ P (on_bracket Z _ _ _)).trans (block_pull B I hx ha hy.le)
  rw [ht] at e
  rw [show C.star ((p : (prism v.resPrime).A)^k) _ = _ from star_of_eq φ (block B I (remaining hx hy.le (height_nonneg _ _))) he] at e
  have hh := last Z I k (fit B (remaining hx hy.le (height_nonneg _ _)))
  rw [scaled_area B] at hh
  have hz : stage (block B I (remaining hx hy.le (height_nonneg _ _)))
      (fun _ => p) k = ⊥ := e
  unfold Erdos366.Columns.block at hz
  rw [hz,BProbe.cap_bot] at hh
  exact (mul_pos (sub_pos.mpr hy) hb).not_ge hh

theorem faithful (I : Sector) (hb : 0 < width s)
    (hx : nu v.resPrime w ∈ Icc 0 (ceiling v.resPrime (k+1) m)) (hw : w ≠ 0) :
    ann (chooseRep (ordinary Z (k+1) m)) (block B I hx) =
      Ideal.span ({(p:(prism v.resPrime).A)^(k+1), L62.bracket _ w} : Set _) := by
  apply peel v.resPrime hw k _ _ _ (detect B I hb hx)
  · rw [mem_ann]
    apply Coeff.star_zero_of
    apply (GermRing.eq_zero (u := Z.U.toFilter) (X := T Z (k+1)) (x := (chooseRep (ordinary Z (k+1) m)).rep ((p:(prism v.resPrime).A)^(k+1)))).mp
    rw [represents,map_pow,map_natCast,← Nat.cast_pow]
    exact GermRing.cast_zero (t_cast Z (k+1))
  · rw [mem_ann,star_of_eq _ _ (on_bracket Z _ _ w)]
    exact block_killed B I hx hw

end
end Erdos366.Action
