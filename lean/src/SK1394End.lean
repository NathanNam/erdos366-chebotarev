import SK1393End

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

local notation "Pack" => pack1392 T e g j a p B
local notation "A₀" => Rows.env (tree1392 T J)

theorem indexed1394 {R : Type*} [SemilatticeSup R] [OrderBot R]
    (f : Fin m → R) (F : J → Fin T.m → R)
    (live : ∀ i u, f (e.symm (.inl (i,u))) = F i u)
    (pad : ∀ y, f (e.symm (.inr y)) = ⊥) :
    univ.sup f = univ.sup fun i => univ.sup (F i) := by
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun i _ =>
    Finset.sup_le fun x _ => (live i x).ge.trans (Finset.le_sup (mem_univ _)))
  rw [← e.symm_apply_apply u]
  cases e u with
  | inl z =>
    rw [live]
    exact Finset.le_sup_of_le (mem_univ z.1) (Finset.le_sup (mem_univ z.2))
  | inr y => rw [pad]; exact bot_le

def shifts1394 (δ : J → Fin T.m → ℝ) (u : Fin m) :=
  (e u).elim (fun z => δ z.1 z.2) (fun _ => 0)

theorem windows1394 (δ : J → Fin T.m → ℝ) :
    wins1181 Pack 0 L (shifts1394 T e δ) =
      univ.sup fun i => ((wins1181 (scaled1165 T (g i) j) (a / (g i).val) L (δ i)).comap
        (fun _ (x : J → T.X) => x i) : Read L.series (fun _ => A₀)) := by
  let f : Fin m → Read L.series (fun _ => A₀) := fun u =>
    (window1392 T p (e u)).read L ((Pack).band u) ((Pack).h u - 0)
      ((window1392 T p (e u)).slope v κ + shifts1394 T e δ u)
  let F : J → Fin T.m → Read L.series (fun _ => A₀) := fun i u =>
    ((T.w u).pull (projection1392 T i)).read L ((T.band u).scale (g i).val (g i).property)
      (T.h u / (g i).val - a / (g i).val) ((T.w u).slope v κ + δ i u)
  refine (indexed1394 T e f F ?_ ?_).trans ?_
  · intro i u
    simp only [f,F,pack1392,Equiv.apply_symm_apply,window1392,
      shifts1394,Sum.elim_inl,sub_zero,sub_div]
    rfl
  · intro y
    have h : ∀ x, ((Pack).w (e.symm (.inr y))).x x = 0 := by
      intro x
      change (window1392 T p (e (e.symm (.inr y)))).x x = 0
      rw [e.apply_symm_apply]
      rfl
    exact padding1165 L Pack _ h _ _ _
  · refine Finset.sup_congr rfl fun i _ => ?_
    exact (windows1181 (scaled1165 T (g i) j) _ L (δ i)
      (D:=A₀) (p:=fun x => x i) (projection1392 T i)).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.indexed1394
#print axioms Erdos366.Skeleton.Neutral.shifts1394
#print axioms Erdos366.Skeleton.Neutral.windows1394
