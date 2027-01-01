import SK1244End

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


def install1245 (I : Sector) (x : ∀ k, D k → M.B)
    (Γ : ProbeCalculus.Internal.Ctx M.series D) (z : Plane) :=
  (rawCtx1238 (I:=I) P₀ M ι₀ a t f g w D₀ x (Γ.shift (fun _ => -z))).shift (fun _ => z)

theorem carry1245 (I : Sector) (x : ∀ k, D k → M.B)
    (Γ : ProbeCalculus.Internal.Ctx M.series D) (z : Plane)
    (W : Read M.series A₀) (y : ∀ k, D k → X k) :
    let R := install1245 P₀ M ι₀ a t f g w D₀ I x Γ z
    let Λ := Γ.request (show ProbeCalculus.Internal.Read M.series A₀ from W).rep y
    let R' := install1245 P₀ M ι₀ a t f g w D₀ I (fun k b => x k b.1) Λ z
    R.price + R.eval W (fun k b => y k b.1.1) - (Γ.price + Γ.eval W y) =
      R'.price - Λ.price := by
  intro R Λ R'
  let W₀ : ProbeCalculus.Internal.Read M.series A₀ := W
  let s := fun _ : M.ι => z
  let p := fun k d => W₀.rep.f k (y k d)
  have h := (swap1244 P₀ M ι₀ a t f g w D₀ I x (Γ.shift (-s))
    (W₀.rep.P.shift (-s)) p).shift s
  have he := h.price
  rw [← shift_att Γ,shift_att] at he
  have ht : (W₀.rep.P.shift (-s)).shift s = W₀.rep.P := by
    rw [ProbeCalculus.Internal.Raw.shift_shift,neg_add_cancel,ProbeCalculus.Internal.Raw.shift_zero]
  have hh : (R.att W₀.rep.P (fun k b => p k b.1.1)).price = R'.price :=
    (congrArg (fun Z => (R.att Z (fun k b => p k b.1.1)).price) ht.symm).trans he
  change R.price + ((R.att W₀.rep.P (fun k b => p k b.1.1)).price - R.price - W₀.rep.P.seed.price)
      - (Γ.price + (Λ.price - Γ.price - W₀.rep.P.seed.price)) = _
  rw [hh]
  abel


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.install1245
#print axioms Erdos366.Skeleton.Neutral.carry1245
