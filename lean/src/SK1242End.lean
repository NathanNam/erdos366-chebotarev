import SK1241End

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


open WindowPrice
variable {Y : Type} [Finite Y] [Nonempty Y] {A₁ : Env Y} (w : Win K A₁)
    {p₁ : ∀ k, D k → Y}

omit [Finite Y] [Nonempty Y] in
theorem descend1242 (t : ℝ) (hl : Γ.Local (fun _ => A₁) p₁)
    (ht : Γ.At (fun _ => up t) p₁) :
    (Γ.shift (fun _ => -up t)).Assigns (fun _ => A₁) p₁ := by
  refine ⟨hl, ?_⟩
  rw [at_shift,zero_sub]
  change Γ.At (- -(fun _ => up t)) p₁
  rwa [neg_neg]

theorem floor1242 (B : Band) (h s t : ℝ) (ht : 0 ≤ t)
    (hl : Γ.Local (fun _ => A₁) p₁) (hf : Γ.At (fun _ => up t) p₁) :
    (Γ.shift (fun _ => -up t)).eval (w.read M B h s) p₁ =
      Γ.eval (w.read M B (h+t) s) p₁ := by
  have he := evaluation1031 (descend1242 M t hl hf) (w.read M B h s) ht
  have hz : (fun _ : M.ι => -up t) + (fun _ => up t) = 0 :=
    funext fun _ => neg_add_cancel _
  rw [shift_shift,hz,shift_zero,Win.raise_read M _ ht,Read.raise_bot ht,sup_comm] at he
  have hx : Γ.Assigns (fun _ => A₁) p₁ := ⟨hl,hf.cool (.of_forall fun _ _ => by simp [ht])⟩
  exact he.symm.trans (earned1024 hx _ (fun _ => id) _ hf)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.descend1242
#print axioms Erdos366.Skeleton.Neutral.floor1242
