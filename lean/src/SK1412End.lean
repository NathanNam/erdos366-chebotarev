import SK1411End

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
local notation "edge" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

variable (v : InfinitePlace K)

variable (b : Fin Q.k)
local notation "I₁" => Fin (Block1162.m (Q.block b))
local notation "C₀" => I₁ × Shell901 D n

local notation "embed" => (@Sigma.mk (Fin (Modes1162.k Q)) (fun r => Fin (Block1162.m (Modes1162.block Q r))) b)
local notation "path" => promote1409 T Q (n:=n) b
local notation "lo" => (fun c : C₀ => edge (path c) k.val)
local notation "hi" => (fun c : C₀ => edge (path c) (k.val+1))
local notation "ω" => Sector.mass (Block1162.sector (Q.block b))
local notation "costL" => (fun c : C₀ => ω / lo c)
local notation "costR" => (fun c : C₀ => ω / hi c)
local notation "xs" => (fun (x : J → T.X) (c : C₀) => signals1408 T Q k g ht a v x (path c))

local notation "ord" => order1411 T Q (n:=n) b
local notation "cols" => Fin (Fintype.card C₀)

def strip1412 (i : cols) : Column911 D n := path (ord i)

theorem stripInj1412 : Function.Injective (strip1412 T Q (n:=n) b) :=
  (inj1409 T Q b).comp (ord).injective

theorem positive1412 : 0 < Fintype.card C₀ := by
  let i : I₁ := ⟨0,(Q.block b).pos⟩
  let z : D := ⟨b,i⟩
  have hv : degree901 (axis904 z n) = n := by
    simpa [degree901] using step904 (0 : D → ℕ) z n
  exact Fintype.card_pos_iff.mpr ⟨i,⟨_,hv⟩⟩

def all1412 : (Σ r : Fin Q.k, Fin (Fintype.card (Fin (Q.block r).m × Shell901 D n))) ≃
    Column911 D n where
  toFun z := strip1412 T Q z.1 z.2
  invFun c := ⟨c.1.1,(order1411 T Q (n:=n) c.1.1).symm (c.1.2,c.2)⟩
  left_inv := by
    rintro ⟨r,i⟩
    change (⟨r,(order1411 T Q (n:=n) r).symm (order1411 T Q r i)⟩ : Σ r : Fin Q.k,
      Fin (Fintype.card (Fin (Q.block r).m × Shell901 D n))) = ⟨r,i⟩
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨r,i⟩,x⟩
    change promote1409 T Q (n:=n) r (order1411 T Q r ((order1411 T Q r).symm (i,x))) = _
    rw [Equiv.apply_symm_apply]
    rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.strip1412
#print axioms Erdos366.Skeleton.Neutral.stripInj1412
#print axioms Erdos366.Skeleton.Neutral.positive1412
#print axioms Erdos366.Skeleton.Neutral.all1412
