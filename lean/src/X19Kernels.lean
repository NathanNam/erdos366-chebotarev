import X19Pull

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {r : Type} [Fintype r]

variable {R : Type} [CommRing R] (C : Coeff u R X) [DecidableEq r]

/-- On a diagonal action the largest subprobe annihilated by the
matrix is the product of the one-coordinate kernels. -/
theorem correction_diagonal (P : r → BProbe L I X) (d : r → R) :
    correction (product P) (actM C (Matrix.diagonal d)) =
      product (fun j => C.ker (d j) (P j)) := by
  symm
  apply BProbe.eq_of_cap_le
  · rw [le_correction,diagonal_pull]
    refine ⟨product_mono fun j => C.ker_le (d j) (P j), ?_⟩
    simp_rw [Coeff.kill_ker]
    exact product_bottom.le
  · rw [cap_correction,diagonal_pull,product_cap,product_cap,product_cap,
      ← Finset.sum_sub_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => (C.cap_ker (d j) (P j)).symm)

variable {p : Nat.Primes} {z : Tilt p} {n : ℕ} {w : ℝ}
    {B : Coeff u (prism p).A X} {G : BProbe L I X} (H : Drop.Model B G z n w)

/-- Equality of probes at any specified common floor. -/
theorem matrix_diagonal (d : r → (prism p).A) (b : Plane) :
    matrixCut H (Matrix.diagonal d) b =
      Probe.pi (fun j => (B.ker (d j) G).raw.shift b) := by
  rw [matrixCut,moved,cut_range]
  change (correction (product (fun _ : r => G)) _).raw.shift b = _
  rw [correction_diagonal,product_shift]

end
end Erdos366.Diagonal
