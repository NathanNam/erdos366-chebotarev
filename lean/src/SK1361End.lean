import SK1360End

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
set_option maxHeartbeats 1350000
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


variable (α₁ β₁ s : Ordinary1178 Q → ℝ)

def correction1361 (i : Ordinary1178 Q) :=
  (given1256 Q i).cut.I.mass *
    (α₁ i/(band1178 Q i).lo + β₁ i/(band1178 Q i).hi +
     ((U i).slope v κ + s i)*(1/(band1178 Q i).lo-1/(band1178 Q i).hi))

theorem subtract1361 :
    let C := prices1253 P₀ M (given1256 Q) U (band1178 Q) (oldTop1256 Q) a (fun _ => off)
      α₁ β₁ s S (site1257 Q (a:=a) S c)
    let r := correction1361 (v:=v) (κ:=κ) Q U α₁ β₁ s
    let d := fun j => (env1274 Q pp U (alphabet998 M P₀ j)).drift (up c)
    let base := Asymptotic.mk M.U (fun j => subtraction1311 Q pp P₀ U S off M j.1)
    let B := ∑ i, charge1336 M S (Q.c i) P₀
    (∑ i, C i) + Asymptotic.mk M.U d + B - base =
      - Asymptotic.const M.U (extra1195 pp S c + ∑ i, r i) := by
  intro C r d base B
  let t := fun i => Asymptotic.mk M.U (fun j => initial1360 Q P₀ M U (a:=a) S c off j.1 i)
  have hC : ∑ i, C i = (∑ i, t i) - Asymptotic.const M.U (∑ i, r i) := by
    rw [map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => rfl
  have hb : base = Asymptotic.const M.U (extra1195 pp S c) +
      (∑ i, t i) + Asymptotic.mk M.U d + B := by
    unfold base t B charge1336
    rw [← Asymptotic.mk_const,← Asymptotic.mk_sum,← Asymptotic.mk_sum,
        ← Asymptotic.mk_add,← Asymptotic.mk_add,← Asymptotic.mk_add]
    apply congrArg (Asymptotic.mk M.U)
    funext j
    exact congrArg (· + ∑ i, deduct1162 (Q.c i) M S P₀ j.1)
      (totalDrift1360 Q pp P₀ M U S c off j).symm
  rw [hC,hb,map_add]
  abel


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.correction1361
#print axioms Erdos366.Skeleton.Neutral.subtract1361
