import SK1262End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open Gauss PowerPrice
variable (U : ∀ i, Win K (signal1256 Q i))
    {X : Type} [Fintype X] (x : Ordinary1178 Q → X → K)
    (κ₀ C₀ δ S : ℝ) (o : Option (K →+* ℂ))

def tilt1263 := raise1259 Q κ₀ δ (o.map InfinitePlace.mk)
def denominators1263 (i : Ordinary1178 Q) : K := (U i).d

def base1263 (i : Ordinary1178 Q) : ℝ :=
  match o with
  | none => 0
  | some σ => baseShift1261 (mode1178 Q i) κ₀ C₀ (scale1158 x (temp1178 Q) σ i)
      (bound1178 Q σ i) (log ‖σ (denominators1263 Q U i)‖)

def tail1263 (i : Ordinary1178 Q) : ℝ :=
  match o with
  | none => 0
  | some σ => tailShift1261 (mode1178 Q i) κ₀ (temp1178 Q σ i)
      (bound1178 Q σ i) (log ‖σ (denominators1263 Q U i)‖)

def initial1263 (i : Ordinary1178 Q) : coords1262 Q i → ℝ :=
  start1261 (S^2*(band1178 Q i).lo) (S*(band1178 Q i).hi) δ (mode1178 Q i)

def scores1263 : ∀ i, coords1262 Q i → ℝ :=
  match o with
  | none => initial1263 Q δ S
  | some σ => shifted1176 (initial1263 Q δ S)
      (radii1177 x (temp1178 Q) (mode1178 Q) (denominators1263 Q U) (bound1178 Q) σ)
      (C₀+1/2) κ₀ (fun i => mode1178 Q i = true)

theorem tiltEq1263 (i : Ordinary1178 Q) :
    tilt1257 Q (tilt1263 Q κ₀ δ o) i = match o with
      | none => if mode1178 Q i then 0 else δ
      | some σ => expShift1261 (mode1178 Q i) κ₀ δ (bound1178 Q σ i) := by
  cases o <;> cases he : Q.r i.1.1 i.1.2 <;>
    simp [tilt1257,tilt1263,raise1259,mode1178,expShift1261,bound1178,he]

theorem matches1263 (i : Ordinary1178 Q) :
    let l := S^2*(band1178 Q i).lo + base1263 Q U x κ₀ C₀ o i
    let u := S*(band1178 Q i).hi + tail1263 Q U κ₀ o i
    (fun j => scores1263 Q U x κ₀ C₀ δ S o i (pick1261 (mode1178 Q i) j)) =
      ![l,l+tilt1257 Q (tilt1263 Q κ₀ δ o) i,l+u] := by
  rw [tiltEq1263]
  cases o with
  | none =>
    simp only [base1263,tail1263,add_zero]
    exact (base1261 _ _ _ _).1
  | some σ =>
    exact radii1261 x (temp1178 Q) (mode1178 Q) (denominators1263 Q U) (bound1178 Q)
      (fun j => S^2*(band1178 Q j).lo) (fun j => S*(band1178 Q j).hi) δ κ₀ C₀ σ i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tilt1263
#print axioms Erdos366.Skeleton.Neutral.denominators1263
#print axioms Erdos366.Skeleton.Neutral.base1263
#print axioms Erdos366.Skeleton.Neutral.tail1263
#print axioms Erdos366.Skeleton.Neutral.initial1263
#print axioms Erdos366.Skeleton.Neutral.scores1263
#print axioms Erdos366.Skeleton.Neutral.tiltEq1263
#print axioms Erdos366.Skeleton.Neutral.matches1263
