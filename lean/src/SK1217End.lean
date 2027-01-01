import SK1216End
import SK1166Power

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


variable (u₀ u₁ u₂ : M.I → M.B)

def image1217 (x : ∀ k, X k → M.R k) (k : M.ι)
    (z : sample1216 (X:=X) (p:=p) P₀ M k) : M.R k :=
  M.red k (u₀ k.1) * x k z.1.1 +
    mix1205 P₀ M ι₀ (fun j => M.red j (u₁ j.1)) k z.1.2 +
    mix1163 P₀ M ι₀ (fun _ j => M.red j (u₂ j.1)) k z.2

include hp in
theorem send1217 {x : ∀ k, X k → M.B} {x' : ∀ k, X k → M.R k}
    (hx : lifts982 (L:=M) I A₀ x x')
    (h₀ : ∀ᶠ m in M.u, u₀ m ∈ (M.lab m).O)
    (h₁ : ∀ᶠ m in M.u, u₁ m ∈ (M.lab m).O)
    (h₂ : ∀ᶠ m in M.u, u₂ m ∈ (M.lab m).O)
    (hQ : 0 < t.Q) (U : M.I → M.B)
    (hU : ∀ᶠ m in M.u, (M.lab m).av (U m) = exp (-(t.Q/M.b m))) :
    ((M.win I .id 0 t.full).read (image1217 P₀ M ι₀ u₀ u₁ u₂ x') :
      Read M.series (lab1216 (p:=p) P₀ M I A₀)).Realizes
      (fun k => (finite991 (M.series.lab k)
        (fun z => U k.1 * wire1216 P₀ M ι₀ u₀ u₁ u₂ x k z)
        (last999 (M.b k.1))).atSite (up t.H)) := by
  have he := lift1216 P₀ M ι₀ hp u₀ u₁ u₂ hx h₀ h₁ h₂
  let r := wire1216 (p:=p) P₀ M ι₀ u₀ u₁ u₂ x
  have hy : ∀ᶠ k in M.U, (lab1216 (p:=p) P₀ M I A₀ k).Typed I
      (fun z => M.red k (r k z)) := he.mono fun k hk => hk.1.post (M.red k)
  have hz : ∀ᶠ k in M.U, (fun z => M.red k (r k z)) = image1217 P₀ M ι₀ u₀ u₁ u₂ x' k :=
    he.mono fun k hk => funext fun z => (hk.2 z).2
  rw [← Probe.read_congr hy hz]
  exact hingePower1166 (M:=M) I t.H hQ U hU r
    (he.mono fun _ h => ⟨h.1,fun z => (h.2 z).1⟩)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.image1217
#print axioms Erdos366.Skeleton.Neutral.send1217
