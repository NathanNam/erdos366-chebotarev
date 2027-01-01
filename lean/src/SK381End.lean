import SK381Seq
import SK333Tel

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


open Finset
variable {N : ℕ} {A : Type} [CommRing A]
    (n : ℕ) (D : A) (c C H B : Fin N → A)
    (a b e f : Fin (N+1) → A) (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
set_option maxHeartbeats 4600000

def final381 : Raw337 A :=
  twist337 (e 0*↑(r 0)) (f 0*↑(s 0)) (seq381 n D c C H B a b e f r s t 0)

theorem anchor381 :
    let z := final381 n D c C H B a b e f r s t
    (1-D ∣ z.u - ∑ j, prod333 e j * a j) ∧
    (1-D ∣ z.v - ∑ j, prod333 f j * b j) := by
  let Y := seq381 n D c C H B a b e f r s t
  have ht := last381 n D c C H B a b e f r s t
  have hg := transfer381 n D c C H B a b e f r s t
  have h₁ := anchored333 e a (fun i => (r i:A)*(Y i).u) (1-D) ht.2.1 (fun i => (hg i).1)
  have h₂ := anchored333 f b (fun i => (s i:A)*(Y i).v) (1-D) ht.2.2 (fun i => (hg i).2)
  rw [← mul_assoc] at h₁ h₂
  exact ⟨h₁,h₂⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.final381
#print axioms Erdos366.Skeleton.Neutral.anchor381
