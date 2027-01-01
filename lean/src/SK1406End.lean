import SK1405End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Sensor
variable {n : ℕ} (k : Fin (n+1))
local notation "D" => labels1392 T Q
local notation "J" => Shell901 D k.val
local notation "Y" => Missing917 D k
local notation "I₀" => interval1392 T Q

variable (g : Factor) {t : ℝ} (ht : 0 < t) (a : ℝ)
local notation "ix" => lookup1405 T Q k
local notation "ρ" => factor1165 I₀ g (k:=Fin.val k)
def reciprocal1406 (x : Factor) : Factor := ⟨x.val⁻¹,inv_pos.mpr x.property⟩
local notation "edge" => edge912 I₀ (reciprocal1406 g) t

def sector1406 (y : Y) : Sector := (Q.block y.val.1.1).sector

def band1406 (ht : 0 < t) (y : Y) : Band :=
  ⟨edge y.val k.val, edge y.val (k.val+1),
    pos912 I₀ (reciprocal1406 g) ht.le _ _, (early912 I₀ (reciprocal1406 g) ht y.val k.val y.property).1⟩

def page1406 (ht : 0 < t) : Test1162 K :=
  pack1392 T ix ρ k.val a (sector1406 T Q k) (band1406 T Q k g ht)

theorem allowed1406 (D₀ : Set ℝ) (h : allowed1162 D₀ T) :
    allowed1162 D₀ (page1406 T Q k g a ht) := by
  apply allowed1392 _ _ _ _ _ _ _ _ h
  intro y
  obtain ⟨_,he⟩ := (Q.block y.val.1.1).full y.val.1.2
  unfold sector1406
  rw [← he]
  exact (h.2.2 _).1

theorem support1406 (V : Finset (FinPlace K))
    (h : ∀ i x v, 1 < (v : FinPlace K).abv (arg1162 T i x) → v ∈ V) :
    ∀ i x v, 1 < (v : FinPlace K).abv (arg1162 (page1406 T Q k g a ht) i x) → v ∈ V :=
  support1392 T ix ρ _ _ _ _ V h

theorem slots1406 (z : J) (i : D) :
    slot905 I₀ (reciprocal1406 g) z.val i =
      (T.band (letter1405 T Q i)).scale (ρ z).val (ρ z).property := by
  have h : (((reciprocal1406 g) * scale901 I₀ z.val).val)⁻¹ = (ρ z).val := by
    change ((g.val)⁻¹ * (scale901 I₀ z.val).val)⁻¹ = g.val / (scale901 I₀ z.val).val
    rw [mul_inv_rev, inv_inv, div_eq_inv_mul]
  apply Band.ext <;> simp only [slot905,Band.lo_scale,Band.hi_scale,h] <;> rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reciprocal1406
#print axioms Erdos366.Skeleton.Neutral.sector1406
#print axioms Erdos366.Skeleton.Neutral.band1406
#print axioms Erdos366.Skeleton.Neutral.page1406
#print axioms Erdos366.Skeleton.Neutral.allowed1406
#print axioms Erdos366.Skeleton.Neutral.support1406
#print axioms Erdos366.Skeleton.Neutral.slots1406
