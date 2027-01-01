import SK1237End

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

def rawCtx1238 (I : Sector) (x : ∀ k, D k → M.B) (Γ : ProbeCalculus.Internal.Ctx M.series D) :
    ProbeCalculus.Internal.Ctx M.series (sample1216 (X:=D) (p:=p) P₀ M) where
  A := lab1216 (p:=p) P₀ M I Γ.A
  b := raw1223 P₀ M ι₀ a t f g w D₀ x Γ.b
  sep := by
    filter_upwards [Γ.sep] with k hk
    have h₁ : (localTaps1218 P₀ M a k).Sep :=
      Body.sep_pi (Y:=fun _ : ↥p => alphabet998 M P₀ k)
        (b:=fun j => Body.tap (M.series.lab k) (up (a j)) id) (fun _ => Body.sep_tap _)
    have h₂ : (terminalTap1218 P₀ M t k).Sep :=
      Body.sep_pi (Y:=fun _ : Fin (0+1) => alphabet998 M P₀ k)
        (b:=fun j => Body.tap (M.series.lab k) (up (t.level j)) id) (fun _ => Body.sep_tap _)
    dsimp only [raw1223]
    rw [← add_assoc]
    exact ((hk.prod h₁).prod h₂).add_right _

theorem noises1238 (I : Sector) (x : ∀ k, D k → M.B) (Γ : ProbeCalculus.Internal.Ctx M.series D)
    (ha : ∀ j, 0 ≤ a j) (ht : t.Valid) :
    let Δ := rawCtx1238 (I:=I) P₀ M ι₀ a t f g w D₀ x Γ
    (Δ.more (fun k => Body.tap (M.series.lab k) 0 (fun z => z.1.2) +
      Body.tap (M.series.lab k) 0 Prod.snd)).price = Δ.price := by
  intro Δ
  let b := fun k =>
    ((Γ.b k).comap (fun z : sample1216 (X:=D) (p:=p) P₀ M k => z.1.1)) +
    (finite991 (M.series.lab k) (direct1223 (p:=p) P₀ M ι₀ f g w D₀ x k)
      (last999 (M.b k.1))).atSite (up t.H)
  refine zero1237 (Y:=fun _ : ↥p => alphabet998 M P₀)
    (Z:=fun _ : Fin (0+1) => alphabet998 M P₀) Δ (fun _ z => z.1.2)
    (fun _ => Prod.snd) a t.level ha ht.level b ?_
  intro k
  simp only [Δ,rawCtx1238,raw1223,localTaps1218,terminalTap1218,Body.comap_add,Body.comap_sum,
    Body.comap_comap,Body.comap_tap,Function.comp_def,id_eq,b]
  ac_rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawCtx1238
#print axioms Erdos366.Skeleton.Neutral.noises1238
