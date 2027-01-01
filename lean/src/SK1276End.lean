import SK1275End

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
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) [Finite L] [Nonempty L]
    (S c off : ℝ)

abbrev col1276 (u : Fin Q.k) := Fin (Q.c u).m
def levels1276 (u : Fin Q.k) := (Q.c u).n
abbrev noises1276 := Box1143 (col1276 Q) (levels1276 Q) L
abbrev joint1276 := whole1273 Q pp U L × noises1276 Q L

def env1276 : Env (joint1276 Q pp U L) :=
  (env1274 Q pp U L).prod (Env.pi fun u => Env.pi fun _ =>
    Env.pi fun _ => Env.atom (Q.c u).sector L)

def f1276 (u : Fin Q.k) (s : whole1273 Q pp U L) (j : Fin (Q.c u).n)
    (i : col1276 Q u) :=
  let C := Q.c u
  arg1162 (A (C.page j)) (C.col j i) ((pp (C.page j)).pr (s.1 (C.page j)))

abbrev edge1276 := Σ u, col1276 Q u × Fin (levels1276 Q u+1)
def bare1276 (t : edge1276 Q) (s : joint1276 Q pp U L) :=
  bare1142 (f1276 Q pp U L t.1) s.1 t.2.1 t.2.2

def hotter1276 {a : ℝ} (t : edge1276 Q) :=
  up (clock967 (start1162 (Q.c t.1) S) S t.2.2 + a)

omit [Finite L] [Nonempty L] in
theorem typed1276 (t : edge1276 Q) :
    (env1276 Q pp U L).Typed (Q.c t.1).sector (bare1276 Q pp U L t) := by
  rcases t with ⟨u,i,k⟩
  change Fin ((Q.c u).n + 1) at k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · intro y z _
    simp [bare1276,bare1142,levels1276]
  · intro y z hyz
    let C := Q.c u
    have hp := (pp (C.page j)).localMap (hyz.1.1 (C.page j))
    have hq := ((A (C.page j)).w (C.col j i)).typed
    rw [(C.legs j i).2.1] at hq
    simp only [bare1276,bare1142,Fin.lastCases_castSucc,f1276,arg1162,levels1276]
    rw [hq hp]

omit [Finite L] [Nonempty L] in
theorem hotterTap1276 (t : edge1276 Q) :
    ((view1273 Q pp U L S 0 off).comap (Prod.fst : joint1276 Q pp U L → _)).Has
      (hotter1276 Q (a:=a) S t) (bare1276 Q pp U L t) := by
  rcases t with ⟨u,i,k⟩
  change Fin ((Q.c u).n + 1) at k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · intro y z _
    simp [bare1276,bare1142,levels1276]
  · let C := Q.c u
    have he : hotter1276 Q (a:=a) S ⟨u,i,j.castSucc⟩ =
        up (shifts1256 A a S 0 (C.page j)) := by
      change up (clock967 (start1162 C S) S j.castSucc + a) = _
      rw [clock56,shifts1256]
      congr 1
      ring
    rw [he]
    intro y z hyz
    have h := (page1273 Q pp U L S 0 off (C.page j)).comap
      (Prod.fst : joint1276 Q pp U L → _)
    simp only [bare1276,bare1142,Fin.lastCases_castSucc,f1276,levels1276]
    exact congrArg (fun x => arg1162 (A (C.page j)) (C.col j i) ((pp (C.page j)).pr x)) (h hyz)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.col1276
#print axioms Erdos366.Skeleton.Neutral.levels1276
#print axioms Erdos366.Skeleton.Neutral.noises1276
#print axioms Erdos366.Skeleton.Neutral.joint1276
#print axioms Erdos366.Skeleton.Neutral.env1276
#print axioms Erdos366.Skeleton.Neutral.f1276
#print axioms Erdos366.Skeleton.Neutral.edge1276
#print axioms Erdos366.Skeleton.Neutral.bare1276
#print axioms Erdos366.Skeleton.Neutral.hotter1276
#print axioms Erdos366.Skeleton.Neutral.typed1276
#print axioms Erdos366.Skeleton.Neutral.hotterTap1276
