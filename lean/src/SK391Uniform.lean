import SK382Pair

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


variable {A : Type} [CommRing A] {N : ℕ}
variable (n : ℕ) (D : A) (c C H B H' B' : Fin N → A)
    (a b e f a' b' : Fin (N+1) → A) (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)

theorem seq391 (j : Fin (N+1)) :
    (seq381 n D c C H B a b e f r s t j).x =
    (seq381 n D c C H' B' a' b' e f r s t j).x := by
  induction j using Fin.reverseInduction with
  | last =>
    exact (last381 n D c C H B a b e f r s t).1.trans
      (last381 n D c C H' B' a' b' e f r s t).1.symm
  | cast i ih =>
    unfold seq381 at *
    rw [Fin.reverseInduction_castSucc,Fin.reverseInduction_castSucc]
    simp only [layer381,step337,twist337,ih]

theorem final391 :
    (final381 n D c C H B a b e f r s t).x =
    (final381 n D c C H' B' a' b' e f r s t).x := by
  exact congrArg ((e 0 * ↑(r 0) * (f 0 * ↑(s 0))) * ·)
    (seq391 n D c C H B H' B' a b e f a' b' r s t 0)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.seq391
#print axioms Erdos366.Skeleton.Neutral.final391
