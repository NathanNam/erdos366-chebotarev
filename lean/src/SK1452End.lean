import SK1451End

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

open SectorTap Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ) (g : Factor)
    (y : Exact1162 T) (m : ℕ) [NeZero m]

variable (X : List (Exact1162 T)) (δ : Fin T.m → ℝ)

def append1452 : Test1162 K :=
  { T with taps := (show List (Tap1162 (env1162 T)) from T.taps) ++ X.map (fun t => finite1450 T t m) }

local notation "F₀" => append1452 T m X
def inherit1452 : Modes1162 F₀ φ where
  k := Q.k
  block i :=
    { m := (Q.block i).m, pos := (Q.block i).pos, col := (Q.block i).col,
      sector := (Q.block i).sector, full := (Q.block i).full, μ := (Q.block i).μ,
      link := (Q.block i).link, left := (Q.block i).left, inj := (Q.block i).inj,
      lo := (Q.block i).lo, hi := (Q.block i).hi, lower := (Q.block i).lower,
      diag := (Q.block i).diag }
  disjoint := Q.disjoint
  r := Q.r
  unchanged := Q.unchanged
  legal := Q.legal

theorem allowed1452 (S : Set ℝ) (hA : allowed1162 S T)
    (hX : ∀ t ∈ X, directions1162 S t.c.I ∧ directions1162 S t.c.J) :
    allowed1162 S F₀ := by
  refine ⟨hA.1,?_,hA.2.2⟩
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact hA.2.1 _ h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact hX z hz

theorem exact1452 :
    raw1439 L T X a δ g =
    raw1439 L T [] a δ g ⊔ extra1451 T L a g X (seq L.U) := by
  simp only [raw1439,List.map_nil,List.toFinset_nil,Finset.sup_empty,sup_bot_eq]
  exact sup_right_comm _ _ _

theorem finite1452 :
    raw1439 L F₀ [] a δ g =
    raw1439 L T [] a δ g ⊔ extra1451 T L a g X (fun _ => m) := by
  let f := fun t : Tap1162 (env1162 T) =>
    ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
      t.c.J 0 (up (max 0 ((t.h - a)/g.val)))).read (fun _ => t.f) :
      Read L.series (fun _ => env1162 T))
  have h (b w : Read L.series (fun _ => env1162 T)) :
      b ⊔ (((show List (Tap1162 (env1162 T)) from T.taps) ++
        X.map (fun t => finite1450 T t m)).map f).toFinset.sup id ⊔ w =
      b ⊔ (T.taps.map f).toFinset.sup id ⊔ w ⊔ extra1451 T L a g X (fun _ => m) := by
    erw [List.map_append,List.map_map,List.toFinset_append,Finset.sup_union]
    rw [← sup_assoc,sup_right_comm]
    rfl
  simp only [raw1439,List.map_nil,List.toFinset_nil,Finset.sup_empty,sup_bot_eq]
  exact h _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.append1452
#print axioms Erdos366.Skeleton.Neutral.inherit1452
#print axioms Erdos366.Skeleton.Neutral.allowed1452
#print axioms Erdos366.Skeleton.Neutral.exact1452
#print axioms Erdos366.Skeleton.Neutral.finite1452
