import X19Product

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {r : Type} [Fintype r]

/-- Perform the one-variable maps in parallel on the same world. -/
def together (f : r → ∀ i, X i →+ X i) (i : ι) : V r X i →+ V r X i where
  toFun y j := f j i (y j)
  map_zero' := funext fun j => map_zero (f j i)
  map_add' y z := funext fun j => map_add (f j i) (y j) (z j)

theorem product_pull (P : r → BProbe L I X) (f : r → ∀ i, X i →+ X i) :
    (product P).pull (together f) = product (fun j => (P j).pull (f j)) := by
  refine BProbe.eq_semantic fun W y hy => ?_
  rw [BProbe.has_pull,and_iff_right hy]
  change W.Has (Probe.pi (fun j => (P j).raw)) _ ↔
    W.Has (Probe.pi (fun j => ((P j).pull (f j)).raw)) y
  rw [World.has_pi,World.has_pi]
  refine forall_congr' fun j => ?_
  rw [BProbe.has_pull,and_iff_right (BProbe.tap_map hy (fun _ v => v j))]
  rfl

variable {R : Type} [CommRing R] (C : Coeff u R X) [DecidableEq r]

omit [∀ i, Finite (X i)] in
theorem diagonal_action (d : r → R) :
    ∀ᶠ i in u, ∀ y, actM C (Matrix.diagonal d) i y =
      together (fun j => C.act (d j)) i y := by
  filter_upwards [C.zero] with i hi y
  funext j
  change ∑ k, C.rep (Matrix.diagonal d j k) i * y k = C.rep (d j) i * y j
  rw [Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq]
  · intro k _ hk
    rw [Matrix.diagonal_apply_ne _ hk.symm,hi,zero_mul]
  · simp

theorem diagonal_pull (P : r → BProbe L I X) (d : r → R) :
    (product P).pull (actM C (Matrix.diagonal d)) =
      product (fun j => C.star (d j) (P j)) :=
  (BProbe.pull_congr _ (diagonal_action C d)).trans
    (product_pull P (fun j => C.act (d j)))

end
end Erdos366.Diagonal
