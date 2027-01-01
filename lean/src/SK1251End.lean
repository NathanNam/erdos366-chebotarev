import SK1250End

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

abbrev together1251 (k : M.ι) := space1203 (p:=p) P₀ M k × vec1163 P₀ M 0 k

def sensor1251 (I : Sector) (x : ∀ k, X k → M.B) (z : Plane) :
    Fresh1247 M.series X (together1251 (p:=p) P₀ M) where
  env k := (env1203 (p:=p) P₀ M k).prod (env1163 I P₀ M 0 k)
  taps k := ((localTaps1218 P₀ M a k).comap Prod.fst +
    (terminalTap1218 P₀ M t k).comap Prod.snd).shift z
  extra k := ((finite991 (M.series.lab k)
    (fun b : X k × together1251 (p:=p) P₀ M k =>
      direct1223 P₀ M ι₀ f g w D₀ x k ((b.1,b.2.1),b.2.2))
    (last999 (M.b k.1))).atSite (up t.H)).shift z
  sep := by
    refine .of_forall fun k => ?_
    have h₁ : (localTaps1218 P₀ M a k).Sep :=
      Body.sep_pi (Y:=fun _ : ↥p => alphabet998 M P₀ k)
        (b:=fun j => Body.tap (M.series.lab k) (up (a j)) id) (fun _ => Body.sep_tap _)
    have h₂ : (terminalTap1218 P₀ M t k).Sep :=
      Body.sep_pi (Y:=fun _ : Fin (0+1) => alphabet998 M P₀ k)
        (b:=fun j => Body.tap (M.series.lab k) (up (t.level j)) id) (fun _ => Body.sep_tap _)
    exact (h₁.prod h₂).shift z


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.together1251
#print axioms Erdos366.Skeleton.Neutral.sensor1251
