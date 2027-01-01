import SK1392End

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

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable {J Y : Type} [Fintype J] {m : ℕ}
    (e : Fin m ≃ (J × Fin T.m) ⊕ Y)
    (g : J → Factor) (j : ℤ) (a : ℝ) (p : Y → Sector) (B : Y → Band)

theorem listing1393 {A H R : Type} [SemilatticeSup R] [OrderBot R]
    (s : List A) (f : J → A → H) (r : H → R) :
    ((univ.toList.flatMap fun i => s.map (f i)).map r).toFinset.sup id =
      univ.sup fun i => ((s.map fun x => r (f i x)).toFinset.sup id) := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact Finset.le_sup_of_le (mem_univ i)
      (Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)) le_rfl)
  · refine Finset.sup_le fun i _ => Finset.sup_le fun x hx => ?_
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨f i u,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,rfl⟩)) le_rfl

theorem transport1393 {X R R' : Type} [SemilatticeSup R] [OrderBot R]
    [SemilatticeSup R'] [OrderBot R'] (s : List X) (r : X → R) (q : X → R')
    (b : R → R') (hb : ∀ x, b (r x) = q x) :
    ((s.map r).toFinset.sup b) = ((s.map q).toFinset.sup id) := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    rw [hb]
    exact Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)) le_rfl
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.le_sup_of_le (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)) (hb y).ge

def bodyRead1393 (U : Test1162 K) (b : ℝ) : Read L.series (fun _ => env1162 U) :=
  (U.body.map fun t => (Read.tap (t.1 - up b) (Y := fun _ => U.X)
    (fun _ => t.2) : Read L.series (fun _ => env1162 U))).toFinset.sup id

def tapRead1393 (U : Test1162 K) (b : ℝ) : Read L.series (fun _ => env1162 U) :=
  (U.taps.map fun t => ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
    t.c.J 0 (up (max 0 (t.h - b)))).read (fun _ => t.f) :
    Read L.series (fun _ => env1162 U))).toFinset.sup id

theorem repeat1393 (i : J) (f : T.X → T.X) (s : Plane) :
    (Read.tap s (Y := fun _ => T.X) (fun _ x => f (x i)) :
      Read L.series (fun _ => (tree1392 T J).env)) =
    Read.tap s (Y := fun _ => J → T.X) (fun _ x _ => f (x i)) := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_tap,World.sees_tap]
  exact and_congr_right fun _ =>
    ⟨fun h => h.map (fun _ y _ => y),fun h => h.map (fun _ y => y i)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listing1393
#print axioms Erdos366.Skeleton.Neutral.transport1393
#print axioms Erdos366.Skeleton.Neutral.bodyRead1393
#print axioms Erdos366.Skeleton.Neutral.tapRead1393
#print axioms Erdos366.Skeleton.Neutral.repeat1393
