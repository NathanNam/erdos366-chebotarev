import SK1251End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}


variable (f g w : M.I → M.B) (D₀ : 𝓞 K)


theorem ordinary1251 (I : Sector) (x : ∀ k, X k → M.B)
    (Γ : ProbeCalculus.Internal.Ctx M.series D) (p₀ : ∀ k, D k → X k)
    (z : Plane) (W : Read M.series A₀) :
    let F := sensor1251 P₀ M ι₀ a t f g w D₀ I x z
    let R := install1245 P₀ M ι₀ a t f g w D₀ I (fun k y => x k (p₀ k y)) Γ z
    amount1247 (attach1247 F Γ p₀) (fun k y => p₀ k y.1) W =
      R.price + R.eval W (fun k y => p₀ k y.1.1) := by
  intro F R
  have h : R.Iso (attach1247 F Γ p₀) (fun _ => (Equiv.prodAssoc ..).symm) := by
    constructor
    · exact .of_forall fun _ _ _ _ => and_assoc.symm
    refine .of_forall fun k => ?_
    simp only [attach1247,arrays1247,F,sensor1251,more_b,prod_b,R,install1245,
      shift_b,rawCtx1238,raw1223,Body.add_shift,Body.comap_add,← Body.comap_shift,
      Body.shift_shift,neg_add_cancel,Body.shift_zero,Body.comap_comap,Function.comp_def,
      Leg.shift_atSite,Leg.comap_atSite,finiteComap1166,add_assoc]
    rfl
  exact invariant1247 R (fun k y => p₀ k y.1.1) h W


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordinary1251
