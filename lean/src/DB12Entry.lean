import DB12Pool
import DA12Closing

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases
open Erdos366.UniformStep (width Fits)
variable {β E : Type} [Field E] [NumberField E] {H : ℕ}

abbrev Pair (β E : Type) [Field E] [NumberField E] := β × Gal(E/ℚ)

def left (r : Entry β E) := log r.lo

def filler (i : Pair β E) (h : ℝ) (hh : 0 ≤ h) (b : Piece) : Entry β E where
  leaf := i.1
  aut := i.2
  lo := 1
  hi := exp (max 0 (span b))
  height := h
  pos := one_pos
  order := Real.one_le_exp_iff.mpr (le_max_left _ _)
  floor := hh

theorem filler_width (i : Pair β E) {h : ℝ} (hh : 0 ≤ h)
    {b : Piece} (pos : 0 < span b) : width (filler i h hh b) = span b := by
  change log (exp (max 0 (span b)) / 1) = _
  rw [div_one,log_exp,max_eq_right pos.le]

def raw (j : Fin H) (a : Piece → Fin H) (i : Pair β E) (h : ℝ) (hh : 0 ≤ h)
    (P : List (Entry β E)) (U : List Piece) : List (Raw H β E) :=
  P.map (Prod.mk j) ++ U.map (fun b => (a b, filler i h hh b))

end
end Erdos366.CommonCuts
