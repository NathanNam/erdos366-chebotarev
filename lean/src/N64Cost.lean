import N64Matrix
import N64Zero
import N64AlgLength

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable (B : Coeff u (prism p).A X) {F : BProbe L I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}

structure Model (B : Coeff u (prism p).A X) (F : BProbe L I X) (z : Tilt p) (n : ℕ) (a : ℝ) : Prop where
  ne : z ≠ 0
  stable : F.Stable
  trivial : cutIdeal p (bracket p z) n ≤ ann B F
  total : F.cap = n * (nu p z * a)
  step : Single B F (nu p z) a

variable {B} {a : ℝ} (H : Model B F z n a)
include H

theorem drop_step (Q : BProbe L I (V r X)) (hq : Q ≤ copies r F)
    (w : r → (prism p).A) (v : Tilt p) (hv : v ≠ 0) (hy : nu p v ≤ nu p z)
    (hp : (p.val : (prism p).A) • w ∈ killed B Q)
    (ht : bracket p v • w ∈ killed B Q) :
    ∃ T ≤ Q, w ∈ killed B T ∧ Q.cap - T.cap ≤ nu p v * a :=
  one_step _ _ _ (compat B r) (copies r F) F (nu p z) a
    (copies_stable H.stable) (diag_le F) H.step Q hq w v hv hy hp ht

theorem total_cap :
    (copies r F).cap = ((Fintype.card r : ℝ) * (n * nu p z)) * a := by
  rw [copies_cap,H.total]
  ring

end
end Erdos366.Drop
