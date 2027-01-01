import SK196Index
import SK196Restrict

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ


open NumberField
variable {K A : Type} [Field K] [NumberField K] [Field A]

def safe196 (t : ℝ) := if 0 < t then t else 1

theorem safePos196 (t : ℝ) : 0 < safe196 t := by
  unfold safe196
  split
  · assumption
  · exact one_pos

def box196 (D : PairData181) (i : K →+* Qbar) (v : FinPlace K) (t : ℝ) :=
  D.warm i (base196 v) (point196 v) (safePos196 t)

/-- Restrict the constant field only. The ambient field, variables,
cold price, positive-temperature samples and means all come from D. -/
def system196 (D : PairData181) (i : K →+* A) (e : A →+* Qbar) :
    Gauss.System i where
  B := D.r.field
  charZero := D.charZero
  arena := restrict196 D.r.arena e
  cold := D.r.lab
  Ω := fun v t => (box196 D (e.comp i) v t).box.Ω
  lab := fun {v t} => (box196 D (e.comp i) v t).box.lab
  mean := fun v t => (box196 D (e.comp i) v t).mean
  cold_emb := by
    intro x
    change D.r.lab.av (D.r.arena.emb (e x)) = _
    rw [D.r.agree]
    by_cases hx : x = 0
    · simp [hx]
    rw [trivAV_eq_one ((map_ne_zero e).mpr hx),
      trivAV_eq_one hx]
  av_base := by
    intro v t ht s x
    have hb := (box196 D (e.comp i) v t).base s x
    exact hb.trans (congrArg (fun z : ℝ => v.abv x ^ z) (ite_eq_left ht))
  generic_cold := (good196 e D.r.good).generic
  generic_lab := fun {v t} s =>
    (good196 e ((box196 D (e.comp i) v t).box.good s)).generic

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.safe196
#print axioms Erdos366.Skeleton.Neutral.safePos196
#print axioms Erdos366.Skeleton.Neutral.box196
#print axioms Erdos366.Skeleton.Neutral.system196
