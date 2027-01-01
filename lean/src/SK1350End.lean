import SK1349End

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

open Sensor Profile ProbeCalculus.Internal.Ctx
abbrev letters1350 (i : Fin Q.k) := Fin (levels1276 Q i+1) × col1276 Q i → L
abbrev space1350 := whole1273 Q pp U L × (∀ i, letters1350 Q L i)

def reorder1350 : joint1276 Q pp U L ≃ space1350 Q pp U L where
  toFun x := (x.1,fun i k => x.2 i k.2 k.1)
  invFun x := (x.1,fun i k l => x.2 i (l,k))
  left_inv _ := rfl
  right_inv _ := rfl

def env1350 : Env (space1350 Q pp U L) :=
  (env1274 Q pp U L).prod (Env.pi fun i => Env.pi fun _ => Env.atom (Q.c i).sector L)

theorem relations1350 :
    (env1276 Q pp U L).IsIso (env1350 Q pp U L) (reorder1350 Q pp U L) := by
  intro _ _ _
  exact ⟨fun h => ⟨h.1, fun i k => h.2 i k.2 k.1⟩,
    fun h => ⟨h.1,fun i k l => h.2 i (l,k)⟩⟩

variable [Finite L] (p : PriceModel)
def taps1350 (u : Fin Q.k) : Body p (letters1350 Q L u) :=
  ∑ k, Body.tap p (up (levels1328 Q S u k)) (fun z => z k)

theorem flat1350 :
    Body.view p (noiseView1277 Q pp U L S) =
    (∑ i, (taps1350 Q L S p i).comap (fun x : space1350 Q pp U L => x.2 i)).comap
      (reorder1350 Q pp U L) := by
  rw [noiseView1277,Body.view_join,Fintype.sum_sigma,Body.comap_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,taps1350,Body.comap_sum,Body.comap_sum,Fintype.sum_prod_type,sum_comm]
  simp only [Body.comap_tap, Function.comp_def]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.letters1350
#print axioms Erdos366.Skeleton.Neutral.space1350
#print axioms Erdos366.Skeleton.Neutral.reorder1350
#print axioms Erdos366.Skeleton.Neutral.env1350
#print axioms Erdos366.Skeleton.Neutral.relations1350
#print axioms Erdos366.Skeleton.Neutral.taps1350
#print axioms Erdos366.Skeleton.Neutral.flat1350
