import SK1391End
import SK1165Zero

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

abbrev tree1392 (J : Type) [Fintype J] : Rows (J → T.X) :=
  Rows.pi fun _ : J => T.rows

theorem projection1392 (i : J) :
    (tree1392 T J).env.Local (env1162 T) (fun x => x i) :=
  fun _ _ _ h => (Rows.pi_rel (fun _ : J => T.rows)).mp h i

def body1392 (i : J) (t : Plane × (T.X → T.X)) :
    Plane × ((J → T.X) → J → T.X) :=
  ((g i).val⁻¹ • (t.1 - up a),fun x _ => t.2 (x i))

def tap1392 (i : J) (t : Tap1162 (env1162 T)) : Tap1162 (tree1392 T J).env :=
  { Y := t.Y, c := t.c, h := (t.h - a) / (g i).val, f := fun x => t.f (x i),
    typed := t.typed.comp (projection1392 T i) }

def window1392 : (J × Fin T.m) ⊕ Y → Win K (tree1392 T J).env
  | .inl (i,u) => (T.w u).pull (projection1392 T i)
  | .inr y => Win.marker (p y) (fun _ => 0) (fun _ _ _ => rfl)

/-- Independent copies with shifted floors and optional zero windows.
Indexing is by a supplied bijection so padding need not be contiguous. -/
def pack1392 : Test1162 K where
  X := J → T.X
  rows := tree1392 T J
  body := univ.toList.flatMap fun i => T.body.map (body1392 T g a i)
  sep := by
    intro x y h
    funext i
    refine T.sep (x i) (y i) fun t ht => ?_
    exact congrFun (h (body1392 T g a i t) (List.mem_flatMap.mpr
      ⟨i,by simp,List.mem_map.mpr ⟨t,ht,rfl⟩⟩)) i
  taps := univ.toList.flatMap fun i => T.taps.map (tap1392 T g a i)
  m := m
  w := window1392 T p ∘ e
  band := fun u => (e u).elim (fun z => (T.band z.2).scale (g z.1).val (g z.1).property) B
  h := fun u => (e u).elim (fun z => (T.h z.2 - a) / (g z.1).val) (fun _ => 0)
  level := j

theorem allowed1392 (D : Set ℝ) (hT : allowed1162 D T)
    (hp : ∀ y, directions1162 D (p y)) :
    allowed1162 D (pack1392 T e g j a p B) := by
  refine ⟨fun i => hT.1 i.2,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
    exact hT.2.1 s hs
  · intro u
    change directions1162 D (window1392 T p (e u)).cut.I ∧
      directions1162 D (window1392 T p (e u)).cut.J
    cases e u with
    | inl z => exact hT.2.2 z.2
    | inr y => exact ⟨hp y,hp y⟩

theorem support1392 (V : Finset (FinPlace K))
    (h : ∀ i x v, 1 < (v : FinPlace K).abv (arg1162 T i x) → v ∈ V) :
    ∀ i x v, 1 < (v : FinPlace K).abv (arg1162 (pack1392 T e g j a p B) i x) → v ∈ V := by
  intro i x v
  change 1 < v.abv (((window1392 T p (e i)).x x : K) / ((window1392 T p (e i)).d : K)) → _
  cases e i with
  | inl z => exact h z.2 (x z.1) v
  | inr y => simp [window1392,Win.marker]

abbrev labels1392 := Σ b, Fin (Q.block b).m
def interval1392 (s : labels1392 T Q) := T.band ((Q.block s.1).col s.2)

theorem number1392 :
    (∃ e : Fin (Fintype.card (labels1392 T Q)) ≃ labels1392 T Q,
      ∀ i, 1 < (interval1392 T Q (e i)).hi / (interval1392 T Q (e i)).lo) ∧
    (IsEmpty (labels1392 T Q) ↔ Q.k = 0) := by
  constructor
  · refine ⟨(Fintype.equivFin _).symm,fun i => ?_⟩
    exact (one_lt_div (Band.pos _)).mpr (Band.lt _)
  · constructor
    · intro he
      by_contra hn
      let b : Fin Q.k := ⟨0,Nat.pos_of_ne_zero hn⟩
      exact he.false ⟨b,⟨0,(Q.block b).pos⟩⟩
    · intro hk
      exact ⟨fun i => (Nat.not_lt_zero i.1.val) (hk ▸ i.1.isLt)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tree1392
#print axioms Erdos366.Skeleton.Neutral.projection1392
#print axioms Erdos366.Skeleton.Neutral.body1392
#print axioms Erdos366.Skeleton.Neutral.tap1392
#print axioms Erdos366.Skeleton.Neutral.window1392
#print axioms Erdos366.Skeleton.Neutral.pack1392
#print axioms Erdos366.Skeleton.Neutral.allowed1392
#print axioms Erdos366.Skeleton.Neutral.support1392
#print axioms Erdos366.Skeleton.Neutral.labels1392
#print axioms Erdos366.Skeleton.Neutral.interval1392
#print axioms Erdos366.Skeleton.Neutral.number1392
