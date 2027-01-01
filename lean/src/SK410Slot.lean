import SK409End
import SK407End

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
set_option maxHeartbeats 8500000
local notation "Y" => seq381 n D c C H B a b e f r s t
variable {L : Type} [Field L] (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v)
  (φ : A →+* L) {R : ℝ}
local notation "X₀" => join407 n D c C H B a b e f r s t
local notation "J₀" => multiplier407 n D c C H B a b e f r s t
local notation "G₀" => residue407 n D c C H B a b e f r s t

def edge410 (e : Fin (N+1) → A) (r : Fin (N+1) → Aˣ) (t : Fin N → Aˣ) (i : Fin N) :=
  normal381 (r i.castSucc) (t i) (e i.succ * ↑(r i.succ))

theorem update410 (i : Fin N) : (Y i.castSucc).x = couple335 n (c i) (X₀ i) (C i) := by
  unfold seq381
  rw [Fin.reverseInduction_castSucc]
  rfl

include hv

theorem slot410 (i : Fin N) (hR : 1 ≤ R) (hc : v (φ (c i)) ≤ R) (hC : v (φ (C i)) ≤ R)
    (hp : v (φ (edge410 e r t i))*R < 1) (hq : v (φ (edge410 f s t i))*R < 1)
    (hd : v ((1-φ D)*φ (edge410 e r t i))*R < 1) (hx : v (φ (Y i.succ).x) ≤ R) :
    v (φ (Y i.castSucc).x) ≤ R ∧
    v (φ (J₀ i)) = 1 ∧ v (φ (G₀ i)) ≤ v (1-φ D) * v (φ (X₀ i)) ∧
    v (φ (G₀ i))*R < 1 := by
  have he : φ (X₀ i) = φ (edge410 e r t i) * φ (edge410 f s t i) * φ (Y i.succ).x := by
    rw [join407,map_mul,map_mul]
    rfl
  have hf := pair409 v hv n hR hc hC hp hq hd hx
  rw [← he] at hf
  rw [update410,multiplier407,residue407]
  simpa only [couple335,unitStep407,gain407,poly335,map_sum,map_mul,map_pow,map_neg,
    map_sub,map_add,map_one] using hf

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edge410
#print axioms Erdos366.Skeleton.Neutral.update410
#print axioms Erdos366.Skeleton.Neutral.slot410
