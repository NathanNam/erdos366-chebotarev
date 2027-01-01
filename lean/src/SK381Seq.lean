import SK381Pair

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

def seq381 (j : Fin (N+1)) : Raw337 A :=
  Fin.reverseInduction (motive:=fun _ => Raw337 A)
    ⟨0, normal381 (r (Fin.last N)) 1 (a (Fin.last N)),
      normal381 (s (Fin.last N)) 1 (b (Fin.last N))⟩
    (fun i => layer381 n D (c i) (C i) (H i) (B i)
      (a i.castSucc) (b i.castSucc) (e i.succ) (f i.succ)
      (r i.castSucc) (s i.castSucc) (r i.succ) (s i.succ) (t i)) j

local notation "Y" => seq381 n D c C H B a b e f r s t

theorem last381 :
    (Y (Fin.last N)).x = 0 ∧
    (r (Fin.last N):A)*(Y (Fin.last N)).u = a (Fin.last N) ∧
    (s (Fin.last N):A)*(Y (Fin.last N)).v = b (Fin.last N) := by
  unfold seq381
  rw [Fin.reverseInduction_last]
  refine ⟨rfl,?_,?_⟩
  · simpa only [Units.val_one,mul_one] using cancel381 (r (Fin.last N)) 1 (a (Fin.last N))
  · simpa only [Units.val_one,mul_one] using cancel381 (s (Fin.last N)) 1 (b (Fin.last N))

theorem transfer381 (i : Fin N) :
    (1-D ∣ (r i.castSucc:A)*(Y i.castSucc).u -
      (a i.castSucc+e i.succ*((r i.succ:A)*(Y i.succ).u))) ∧
    (1-D ∣ (s i.castSucc:A)*(Y i.castSucc).v -
      (b i.castSucc+f i.succ*((s i.succ:A)*(Y i.succ).v))) := by
  have h := pair381 n D (c i) (C i) (H i) (B i)
    (a i.castSucc) (b i.castSucc) (e i.succ) (f i.succ)
    (r i.castSucc) (s i.castSucc) (r i.succ) (s i.succ) (t i) (Y i.succ)
  unfold seq381
  rw [Fin.reverseInduction_castSucc]
  exact ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h.1,
    dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.seq381
#print axioms Erdos366.Skeleton.Neutral.last381
#print axioms Erdos366.Skeleton.Neutral.transfer381
