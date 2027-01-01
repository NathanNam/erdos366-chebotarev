import SK1240End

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


def extra1241 (I : Sector) (b : ℝ) (s : Plane) : ℝ :=
  (Env.pi fun j : ↥p => Env.atom j.val (letters996 P₀ b)).drift s +
  (Env.pi fun _ : Fin (0+1) => Env.atom I (letters996 P₀ b)).drift s

theorem translation1241 (I : Sector) (Γ : ProbeCalculus.Internal.Ctx M.series D)
    (F : ProbeCalculus.Internal.Ctx M.series (sample1216 (X:=D) (p:=p) P₀ M))
    (hf : F.A = lab1216 (p:=p) P₀ M I Γ.A) (s : Plane) :
    (F.shift (fun _ => s)).price - (Γ.shift (fun _ => s)).price =
      F.price - Γ.price + Asymptotic.mk M.U
        (fun k => extra1241 (p:=p) P₀ I (M.b k.1) s) := by
  have h : (fun k => (F.A k).drift s) =
      fun k => (Γ.A k).drift s + extra1241 (p:=p) P₀ I (M.b k.1) s := by
    funext k
    rw [hf]
    dsimp only [lab1216]
    rw [ProbeCalculus.Internal.drift_prod (M.series.lab k),
      ProbeCalculus.Internal.drift_prod (M.series.lab k),add_assoc]
    rfl
  rw [price_shift,price_shift,h,Asymptotic.mk_add]
  abel

variable (f g w : M.I → M.B) (D₀ : 𝓞 K)

theorem physical1241 (I : Sector) (x : ∀ k, D k → M.B)
    (Γ : ProbeCalculus.Internal.Ctx M.series D) (z : Plane) :
    let Δ := Γ.shift (fun _ => -z)
    let R := rawCtx1238 (I:=I) P₀ M ι₀ a t f g w D₀ x Δ
    (R.shift (fun _ => z)).price - Γ.price =
      R.price - Δ.price + Asymptotic.mk M.U
        (fun k => extra1241 (p:=p) P₀ I (M.b k.1) z) := by
  intro Δ R
  have h := translation1241 P₀ M I Δ R rfl z
  have he : Δ.shift (fun _ => z) = Γ := by
    unfold Δ
    rw [shift_shift,show (fun _ : M.ι => -z) + (fun _ => z) = 0 by
      funext k; exact neg_add_cancel z,shift_zero]
  rw [he] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra1241
#print axioms Erdos366.Skeleton.Neutral.translation1241
#print axioms Erdos366.Skeleton.Neutral.physical1241
