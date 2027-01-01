import SK1243End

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

def interchange1244 (D E Y Z : Type) :
    ((D × Y) × Z) × E ≃ ((D × E) × Y) × Z where
  toFun x := (((x.1.1.1,x.2),x.1.1.2),x.1.2)
  invFun x := (((x.1.1.1,x.1.2),x.2),x.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {J : M.ι → Type} [∀ k, Finite (J k)] [∀ k, AddCommGroup (J k)]

theorem swap1244 (I : Sector) (x : ∀ k, D k → M.B)
    (Γ : ProbeCalculus.Internal.Ctx M.series D) (W : ProbeCalculus.Internal.Raw M.series J)
    (y : ∀ k, D k → J k) :
    (rawCtx1238 (I:=I) P₀ M ι₀ a t f g w D₀ (fun k z => x k z.1) (Γ.att W y)).Iso
      ((rawCtx1238 (I:=I) P₀ M ι₀ a t f g w D₀ x Γ).att W (fun k z => y k z.1.1))
      (fun _ => interchange1244 ..) where
  env := .of_forall fun _ _ _ _ =>
    ⟨fun h => ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩⟩
  body := by
    refine .of_forall fun k => ?_
    simp only [rawCtx1238,raw1223,att_b,Body.comap_add,Body.comap_comap,Function.comp_def,
      Leg.comap_atSite,finiteComap1166]
    simp only [add_assoc]
    have aux {G : Type 1} [AddCommMonoid G] (u a b c e : G) :
        u + (a + (b + (c + e))) = u + (e + (a + (b + c))) := by ac_rfl
    exact aux (G:=Body (M.series.lab k) (sample1216 (X:=D) (p:=p) P₀ M k × W.Y k)) _ _ _ _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.interchange1244
#print axioms Erdos366.Skeleton.Neutral.swap1244
