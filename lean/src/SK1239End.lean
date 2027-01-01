import SK1238End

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


open Sensor World
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}


variable (f g w : M.I → M.B) (D₀ : 𝓞 K)

theorem project1239 (I : Sector) (x : ∀ k, X k → M.B)
    (hΓ : Γ.Assigns A₀ p₀) (ha : ∀ j, 0 ≤ a j) (ht : t.Valid)
    {R : Read M.series (lab1216 (p:=p) P₀ M I A₀)}
    (hR : R.Realizes (raw1223 P₀ M ι₀ a t f g w D₀ x (fun _ => 0))) :
    let F := (Γ.prod (base M.series (env1203 (p:=p) P₀ M))).prod
      (base M.series (env1163 I P₀ M 0))
    let r := ProbeCalculus.Internal.grid (ProbeCalculus.Internal.grid p₀
      (fun k => @id (space1203 (p:=p) P₀ M k))) (fun k => @id (vec1163 P₀ M 0 k))
    F.eval R r = (rawCtx1238 (I:=I) P₀ M ι₀ a t f g w D₀
      (fun k => x k ∘ p₀ k) Γ).price - Γ.price := by
  intro F r
  let Δ := rawCtx1238 (I:=I) P₀ M ι₀ a t f g w D₀ (fun k => x k ∘ p₀ k) Γ
  let b := fun k => (raw1223 P₀ M ι₀ a t f g w D₀ x (fun _ => 0) k).comap (r k)
  let d := fun k => Body.tap (M.series.lab k) 0
    (fun z : sample1216 (X:=D) (p:=p) P₀ M k => z.1.2) +
    Body.tap (M.series.lab k) 0 (Prod.snd : sample1216 (X:=D) (p:=p) P₀ M k → _)
  have h : F.more b = Δ.more d := by
    refine ProbeCalculus.Internal.Ctx.ext rfl ?_
    funext k
    simp only [F,Δ,r,b,d,rawCtx1238,raw1223,more_b,prod_b,base_b,Body.comap_add,Body.comap_zero,
      Body.comap_tap,Body.comap_comap,Function.comp_def,id_eq,zero_add,
      Leg.comap_atSite,finiteComap1166]
    abel
  have hl := (hΓ.prod (assigns_base M.series (env1203 (p:=p) P₀ M))).prod
    (assigns_base M.series (env1163 I P₀ M 0))
  have hf : F.price = Γ.price := by
    unfold F
    rw [price_prod,price_prod,price_base,price_base,add_zero,add_zero]
  refine (show F.eval R r = (F.more b).price - F.price from
    (show ProbeCalculus.Internal.Read.Realizes R _ from hR) hl).trans ?_
  rw [h,hf]
  exact congrArg (· - Γ.price) (noises1238 P₀ M ι₀ a t f g w D₀ I
    (fun k => x k ∘ p₀ k) Γ ha ht)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.project1239
