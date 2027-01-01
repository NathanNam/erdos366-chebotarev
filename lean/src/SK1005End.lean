import SK1003End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K U X D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector) [Finite X] [Nonempty X]
    (A : Env X) (P : Finset Nat.Primes) {F : Type} [Field F]
    (σ : F →+* L.B) [Fintype D] {N : ℕ}
set_option maxHeartbeats 12700000
set_option maxRecDepth 52000

variable (bare : Read L.series (fun _ => A)) (l : Fin (N+1) → D → ℝ)
  (h : Fin N → D → ℝ) (f : Fin N → D → X → F)

def bands1005 (k : Fin N) (i : D) :=
  rise 0 (h k i) (Set.Ico (l k.castSucc i) (l k.succ i))

def windows1005 : Read L.series (fun _ => A) :=
  bare ⊔ univ.sup fun k =>
    demand944 (Cut.full I) (fun _ => A) (fun i j x => L.red j (σ (f k i x)))
      (bands1005 l h k)

theorem ordinary1005 (hv : ∀ k i, A.Typed I (f k i)) (levels : U → ℝ) (k : Fin N) :
    demand944 (Cut.full I) (tagged998 I (fun _ => A) P U)
      (fun i j z => L.red j (signal1003 P σ U (f k i) j z)) (bands1005 l h k) ≤
    (windows1005 I A σ bare l h f).prod (noise986 L.series I (alphabet998 L P) levels) := by
  apply Read.le_iff.mpr
  intro W Z H
  have hx := (sees_finset_sup.mp (sees_sup.mp (sees_prod.mp H).1).2).2 k (mem_univ k)
  have ht (i : D) : ∀ᶠ j in L.U, A.Typed I (fun x => L.red j (σ (f k i x))) :=
    .of_forall fun j _ _ e => congrArg (L.red j) (congrArg σ (hv k i e))
  have hs := ((sees944 (Cut.full I) (fun _ => A)
    (fun i j x => L.red j (σ (f k i x))) ht (bands1005 l h k) W
    (fun j q => (Z j q).1)).mp hx).2
  refine (sees944 (Cut.full I) _ _ ?_ _ W Z).mpr ⟨H.assigns,hs⟩
  exact fun i => .of_forall fun j _ _ e => congrArg (L.red j) (congrArg σ (hv k i e.1))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bands1005
#print axioms Erdos366.Skeleton.Neutral.windows1005
#print axioms Erdos366.Skeleton.Neutral.ordinary1005
