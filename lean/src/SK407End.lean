import SK407Affine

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
set_option maxHeartbeats 6500000
local notation "Y" => seq381 n D c C H B a b e f r s t

def join407 (i : Fin N) : A :=
  normal381 (r i.castSucc) (t i) (e i.succ * ↑(r i.succ)) *
  normal381 (s i.castSucc) (t i) (f i.succ * ↑(s i.succ)) * (Y i.succ).x

local notation "X₀" => join407 n D c C H B a b e f r s t

def multiplier407 (i : Fin N) := unitStep407 n D (c i) (X₀ i)
def residue407 (i : Fin N) := gain407 n D (c i) (X₀ i)

local notation "J" => multiplier407 n D c C H B a b e f r s t
local notation "G₀" => residue407 n D c C H B a b e f r s t

theorem both407 :
    let u := final381 n D c C H B a b e f r s t
    (u.u - ∑ j, prefix407 e J j * a j =
      ∑ i : Fin N, prod333 (rotated407 e J) i.castSucc *
        ((r i.castSucc:A)*↑(t i)*G₀ i*B i)) ∧
    (u.v - ∑ j, prefix407 f J j * b j =
      ∑ i : Fin N, prod333 (rotated407 f J) i.castSucc *
        ((s i.castSucc:A)*↑(t i)*G₀ i*H i)) := by
  have ht := last381 n D c C H B a b e f r s t
  have hs (i : Fin N) :
      (r i.castSucc:A)*(Y i.castSucc).u = J i *
        (a i.castSucc+e i.succ*((r i.succ:A)*(Y i.succ).u)) + (r i.castSucc:A)*↑(t i)*G₀ i*B i := by
    have h := slot407 n D (c i) (X₀ i) (a i.castSucc) (e i.succ)
      (Y i.succ).u (B i) (r i.castSucc) (t i) (r i.succ)
    unfold seq381
    rw [Fin.reverseInduction_castSucc]
    exact h
  have hv (i : Fin N) :
      (s i.castSucc:A)*(Y i.castSucc).v = J i *
        (b i.castSucc+f i.succ*((s i.succ:A)*(Y i.succ).v)) + (s i.castSucc:A)*↑(t i)*G₀ i*H i := by
    have h := slot407 n D (c i) (X₀ i) (b i.castSucc) (f i.succ)
      (Y i.succ).v (H i) (s i.castSucc) (t i) (s i.succ)
    unfold seq381
    rw [Fin.reverseInduction_castSucc]
    exact h
  have hu := resolve407 e a (fun i => (r i:A)*(Y i).u) J
    (fun i => (r i.castSucc:A)*↑(t i)*G₀ i*B i) ht.2.1 hs
  have hw := resolve407 f b (fun i => (s i:A)*(Y i).v) J
    (fun i => (s i.castSucc:A)*↑(t i)*G₀ i*H i) ht.2.2 hv
  rw [← mul_assoc] at hu hw
  exact ⟨hu,hw⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.join407
#print axioms Erdos366.Skeleton.Neutral.multiplier407
#print axioms Erdos366.Skeleton.Neutral.residue407
#print axioms Erdos366.Skeleton.Neutral.both407
