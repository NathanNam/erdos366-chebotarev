import SK1272End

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

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type)
    (S c off : ℝ)

abbrev whole1273 := sample1254 pp × pool1268 Q U L
def floor1273 {a : ℝ} (i : Ordinary1178 Q) := site1257 Q (a:=a) S c i - (a+S)
def pieces1273 {a : ℝ} (i : Ordinary1178 Q) (j : piece1268 Q U i) :=
  tops1211 (U i).cut (oldTop1256 Q i) off j + S + floor1273 Q (a:=a) S c i

def pageViews1273 : View Plane (whole1273 Q pp U L) :=
  View.join fun u => ((view1180 (pp u).taps).map (· + up (shifts1256 A a S c u))).comap
    (fun z => z.1 u)

def noises1273 : View Plane (whole1273 Q pp U L) :=
  View.join fun i : Ordinary1178 Q =>
    (View.join fun j : piece1268 Q U i =>
      View.copy (up (pieces1273 Q U (a:=a) S c off i j)) (fun z => (z.2 i).1 j)) ⊔
    View.copy (up (floor1273 Q (a:=a) S c i)) (fun z => (z.2 i).2 0)

def view1273 := pageViews1273 Q pp U L S c ⊔ noises1273 Q pp U L S c off

theorem page1273 (u : Fin n) :
    (view1273 Q pp U L S c off).Has (up (shifts1256 A a S c u)) (fun z => z.1 u) := by
  let f := fun u => ((view1180 (pp u).taps).map (· + up (shifts1256 A a S c u))).comap
    (fun z : whole1273 Q pp U L => z.1 u)
  have h := ((zero1180 (pp u).taps).map (· + up (shifts1256 A a S c u))).comap
    (fun z : whole1273 Q pp U L => z.1 u)
  rw [zero_add] at h
  exact (h.mono (View.le_join f u)).sup_left

theorem stations1273 (i : Ordinary1178 Q) :
    let V := view1273 Q pp U L S c off
    (∀ j, V.Has (up (pieces1273 Q U (a:=a) S c off i j)) (fun z => (z.2 i).1 j)) ∧
    V.Has (up (floor1273 Q (a:=a) S c i)) (fun z => (z.2 i).2 0) := by
  intro V
  let f := fun (i : Ordinary1178 Q) (j : piece1268 Q U i) =>
    View.copy (up (pieces1273 Q U (a:=a) S c off i j)) (fun z : whole1273 Q pp U L => (z.2 i).1 j)
  let g := fun i => View.copy (up (floor1273 Q (a:=a) S c i))
    (fun z : whole1273 Q pp U L => (z.2 i).2 0)
  have h : View.join (f i) ⊔ g i ≤ V := le_sup_of_le_right
    (View.le_join (fun k => View.join (f k) ⊔ g k) i)
  exact ⟨fun j => View.copy_le_iff.mp ((View.le_join (f i) j).trans (le_sup_left.trans h)),
    View.copy_le_iff.mp (le_sup_right.trans h)⟩

theorem separates1273 : (view1273 Q pp U L S c off).Separates := by
  intro y z h
  refine Prod.ext (funext fun u => page1273 Q pp U L S c off u (h _)) ?_
  refine funext fun i => Prod.ext (funext fun j =>
    (stations1273 Q pp U L S c off i).1 j (h _)) ?_
  funext j
  have hj : j = 0 := Subsingleton.elim .. 
  rw [hj]
  exact (stations1273 Q pp U L S c off i).2 (h _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.whole1273
#print axioms Erdos366.Skeleton.Neutral.floor1273
#print axioms Erdos366.Skeleton.Neutral.pieces1273
#print axioms Erdos366.Skeleton.Neutral.pageViews1273
#print axioms Erdos366.Skeleton.Neutral.noises1273
#print axioms Erdos366.Skeleton.Neutral.view1273
#print axioms Erdos366.Skeleton.Neutral.page1273
#print axioms Erdos366.Skeleton.Neutral.stations1273
#print axioms Erdos366.Skeleton.Neutral.separates1273
