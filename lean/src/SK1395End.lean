import SK1394End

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

theorem copies1395 (U : J → Read L.series (fun _ => env1162 T)) :
    (univ.sup fun i => ((U i).comap (fun _ (x : J → T.X) => x i) :
      Read L.series (fun _ => A₀))).cost = (Read.pi U).cost := by
  let D := Env.pi (fun _ : J => env1162 T)
  have hi : (A₀).IsIso D (Equiv.refl _) :=
    fun _ _ _ => Rows.pi_rel (fun _ : J => T.rows)
  have he : ∀ᶠ _ in L.U.toFilter, (A₀).Local D id :=
    .of_forall fun _ i x y h => (hi i x y).mp h
  refine Eq.trans ?_ (Read.cost_comap (f:=fun _ => Equiv.refl _) (B:=fun _ => A₀)
    (.of_forall fun _ => hi) (Read.pi U))
  apply congrArg Read.cost
  change _ = ((Read.pi U).comap (fun _ => id) : Read L.series (fun _ => A₀))
  rw [Read.pi,Read.comap_finset_sup he]
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : ∀ᶠ _ in L.U.toFilter, D.Local (env1162 T) (fun x => x i) :=
    .of_forall fun _ _ _ _ r => r i
  exact (Read.comap_comap h he (U i)).symm

theorem combine1395 (R S W : J → Read L.series (fun _ => env1162 T)) :
    ((univ.sup fun i => ((R i).comap (fun _ (x : J → T.X) => x i) :
      Read L.series (fun _ => A₀))) ⊔
    (univ.sup fun i => (S i).comap (fun _ x => x i)) ⊔
    (univ.sup fun i => (W i).comap (fun _ x => x i))).cost =
      (Read.pi (fun i => R i ⊔ S i ⊔ W i)).cost := by
  rw [← copies1395 T L,← split1195,← split1195]
  apply congrArg Read.cost
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : ∀ᶠ _ in L.U.toFilter, (A₀).Local (env1162 T) (fun x => x i) :=
    .of_forall fun _ => projection1392 T i
  rw [Read.comap_sup h,Read.comap_sup h]

theorem packed1395 (δ : J → Fin T.m → ℝ) :
    value1162 L Pack 0 (shifts1394 T e δ) =
      ∑ i, reported1162 L T [] a (δ i) (g i) / (g i).val := by
  let C := fun i => scaled1165 T (g i) j
  let b := fun i => a / (g i).val
  change st (bodyRead1393 L Pack 0 ⊔ tapRead1393 L Pack 0 ⊔
    wins1181 Pack 0 L (shifts1394 T e δ)).cost = _
  rw [body1393,taps1393,windows1394]
  refine Eq.trans ?_ (product1165 L T g j a δ)
  exact congrArg st (combine1395 T L (fun i => bodyRead1393 L (C i) (b i))
    (fun i => tapRead1393 L (C i) (b i)) (fun i => wins1181 (C i) (b i) L (δ i)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.copies1395
#print axioms Erdos366.Skeleton.Neutral.combine1395
#print axioms Erdos366.Skeleton.Neutral.packed1395
