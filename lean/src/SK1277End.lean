import SK1276End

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

def noiseCoord1277 (t : edge1276 Q) (z : joint1276 Q pp U L) :=
  z.2 t.1 t.2.1 t.2.2
def noiseSite1277 (t : edge1276 Q) :=
  up (height961 (levels1162 (Q.c t.1) S) (clock967 (start1162 (Q.c t.1) S) S) t.2.2 t.2.1)
def noiseView1277 : View Plane (joint1276 Q pp U L) :=
  View.join fun t => View.copy (noiseSite1277 Q S t) (noiseCoord1277 Q pp U L t)
def fullView1277 :=
  (view1273 Q pp U L S 0 off).comap (Prod.fst : joint1276 Q pp U L → _) ⊔
    noiseView1277 Q pp U L S
theorem visible1277 (t : edge1276 Q) :
    (fullView1277 Q pp U L S off).Has (noiseSite1277 Q S t) (noiseCoord1277 Q pp U L t) :=
  View.copy_le_iff.mp (le_sup_of_le_right (View.le_join
    (fun j => View.copy (noiseSite1277 Q S j) (noiseCoord1277 Q pp U L j)) t))

theorem sector1277 (t : edge1276 Q) :
    (env1276 Q pp U L).Typed (Q.c t.1).sector (noiseCoord1277 Q pp U L t) :=
  fun {_ _} h => h.2 t.1 t.2.1 t.2.2 le_rfl

theorem separates1277 : (fullView1277 Q pp U L S off).Separates := by
  intro y z h
  refine Prod.ext (separates1273 Q pp U L S 0 off (fun k => (h k).1)) ?_
  exact funext fun u => funext fun i => funext fun j =>
    visible1277 Q pp U L S off ⟨u,i,j⟩ (h _)

def colder1277 (β : ℝ) (t : edge1276 Q) :=
  up (clock967 (start1162 (Q.c t.1) S) S t.2.2 - β)

def cascadeView1277 (β : ℝ) :=
  include1272 (fullView1277 Q pp U L S off) (colder1277 Q S β) (bare1276 Q pp U L) univ

theorem cascade1277 [Finite L] [Nonempty L] {β : ℝ} (hb : -a ≤ β) :
    let V := fullView1277 Q pp U L S off
    let W := cascadeView1277 Q pp U L S off β
    V ≤ W ∧ W.Separates ∧
      (∀ t, W.Has (colder1277 Q S β t) (bare1276 Q pp U L t) ∧
        W.Has (noiseSite1277 Q S t) (noiseCoord1277 Q pp U L t)) ∧
      ∀ (D : PriceModel) (q : Body D (joint1276 Q pp U L)),
        (Body.view D W + q).cost (env1276 Q pp U L) =
          (Body.view D V + q).cost (env1276 Q pp U L) := by
  intro V W
  have h := place1272 (env1276 Q pp U L) V (separates1277 Q pp U L S off)
    (colder1277 Q S β) (bare1276 Q pp U L)
    (fun t => (hotterTap1276 Q pp U L S off t).sup_left)
    (typed1276 Q pp U L) (fun t r _ => by
      simp only [colder1277,hotter1276,temp_up]
      linarith only [hb])
  exact ⟨h.1,h.2.1,fun t => ⟨h.2.2.1 t,(visible1277 Q pp U L S off t).mono h.1⟩,h.2.2.2⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noiseCoord1277
#print axioms Erdos366.Skeleton.Neutral.noiseSite1277
#print axioms Erdos366.Skeleton.Neutral.noiseView1277
#print axioms Erdos366.Skeleton.Neutral.fullView1277
#print axioms Erdos366.Skeleton.Neutral.visible1277
#print axioms Erdos366.Skeleton.Neutral.sector1277
#print axioms Erdos366.Skeleton.Neutral.separates1277
#print axioms Erdos366.Skeleton.Neutral.colder1277
#print axioms Erdos366.Skeleton.Neutral.cascadeView1277
#print axioms Erdos366.Skeleton.Neutral.cascade1277
