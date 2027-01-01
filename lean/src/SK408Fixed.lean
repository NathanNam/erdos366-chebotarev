import SK407End
import SK391Uniform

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
    (n : ℕ) (D : A) (c C : Fin N → A) (e f : Fin (N+1) → A)
    (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
set_option maxHeartbeats 5900000

def common408 := multiplier407 n D c C 0 0 0 0 e f r s t
def scalar408 := residue407 n D c C 0 0 0 0 e f r s t

theorem fixed408 (H B : Fin N → A) (a b : Fin (N+1) → A) :
    multiplier407 n D c C H B a b e f r s t = common408 n D c C e f r s t ∧
    residue407 n D c C H B a b e f r s t = scalar408 n D c C e f r s t := by
  have he : join407 n D c C H B a b e f r s t = join407 n D c C 0 0 0 0 e f r s t := by
    funext i
    unfold join407
    rw [seq391 n D c C H B 0 0 a b e f 0 0 r s t i.succ]
  constructor <;> funext i <;>
    simp only [common408,scalar408,multiplier407,residue407,he]

def debit408 (e : Fin (N+1) → A) (r : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
    (J g : Fin N → A) (i : Fin N) :=
  prod333 (rotated407 e J) i.castSucc * ((r i.castSucc:A)*↑(t i)*g i)

theorem split408 (H B : Fin N → A) (a b : Fin (N+1) → A) :
    let u := final381 n D c C H B a b e f r s t
    let J := common408 n D c C e f r s t
    let g := scalar408 n D c C e f r s t
    (u.u - ∑ j, prefix407 e J j * a j = ∑ i, debit408 e r t J g i * B i) ∧
    (u.v - ∑ j, prefix407 f J j * b j = ∑ i, debit408 f s t J g i * H i) := by
  have h := both407 n D c C H B a b e f r s t
  obtain ⟨hj,hg⟩ := fixed408 n D c C e f r s t H B a b
  simpa only [hj,hg,debit408,mul_assoc] using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common408
#print axioms Erdos366.Skeleton.Neutral.scalar408
#print axioms Erdos366.Skeleton.Neutral.fixed408
#print axioms Erdos366.Skeleton.Neutral.debit408
#print axioms Erdos366.Skeleton.Neutral.split408
