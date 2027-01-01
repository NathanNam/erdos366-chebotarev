import SK379Schedule
import SK379Level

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


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open Census Masked LiftChain NumberField Finset Interlace
variable {K : Type} [Field K] [NumberField K] {M j : ℕ}
open Net
set_option maxHeartbeats 5800000
variable (T : Slots K M)

theorem off379 (v : Move K n j) : number379 T v ≠ 2 * mid379 M n := by
  have h := bound379 T (height379 v)
  unfold number379 level379
  split_ifs <;> omega

theorem key379 (hm : StrictMono (mesh n j)) (v w : Option (Move K n j)) :
    score379 T v = score379 T w ↔ compact374 T v = compact374 T w := by
  cases v with
  | none =>
    cases w with
    | none => exact iff_of_true rfl rfl
    | some w =>
      refine iff_of_false (off379 T w).symm ?_
      simp [compact374]
  | some v =>
    cases w with
    | none =>
      refine iff_of_false (off379 T v) ?_
      simp [compact374]
    | some w =>
      simp only [compact374,Option.map_some,Option.some.injEq]
      exact phase_eq379 T hm v w

theorem used379 (C : Axis T) (hj : 0 < j) (v : Move K n j) (hv : used T C v) :
    score379 T (some v) = tag379 T n (action n v.2.2.1 v.1 v.2.2.2) := by
  have ha := used_axis T C n j hv
  rw [used,sameProfile T C ha] at hv
  have hh := (selects T n _ _ _ hj _).mp hv
  change number379 T v = _
  rw [number379,ite_eq_left hh]
  rfl

theorem grid379 (j N : ℕ) (hj : 0 < j) :
    ∃ n, N ≤ n ∧ 0 < n ∧ Even n ∧ StrictMono (mesh n j) := by
  refine ⟨2*j*(N+1),?_,by positivity,?_,?_⟩
  · have h := Nat.mul_le_mul_right (N+1) (show 1 ≤ 2*j by omega)
    omega
  · exact ⟨j*(N+1),by rw [mul_assoc,two_mul]⟩
  · intro a b h
    have hm (k : ℕ) : mesh (2*j*(N+1)) j k = (N+1)*k := by
      rw [Interlace.mesh,mul_assoc (2*j),Nat.mul_div_cancel_left _ (by positivity)]
    rw [hm,hm]
    exact Nat.mul_lt_mul_of_pos_left h (by omega)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.off379
#print axioms Erdos366.Skeleton.Neutral.key379
#print axioms Erdos366.Skeleton.Neutral.used379
#print axioms Erdos366.Skeleton.Neutral.grid379
