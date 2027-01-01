import SK453End
import SK447End
import SK384End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N m : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (w : F) (i k : Fin 2) (p : Fin N → Fin (2*(m+1)))
local notation "ν₀" => Var (P.Assign b) P.Term
set_option maxHeartbeats 8900000

variable
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F

local notation "Z₀" => spin453 P b w i k p τ z

def relay454 (s : Fin 2) (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ) (j : Fin N) : ℂ :=
  τ (ratio442 r t j) * (z (some (pulse290 P b s j.succ)) * τ (r j.succ))

def strand454 (s : Fin 2) (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ) (j : Fin N) : V₀ :=
  normal381 (Units.map MvPolynomial.C.toMonoidHom (r j.castSucc))
    (Units.map MvPolynomial.C.toMonoidHom (t j))
    (edge333 P b f₀ s j.succ * MvPolynomial.C (r j.succ : F))

theorem rotated454 (s : Fin 2) (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ) (j : Fin N) :
    ev331 U₀ τ Z₀ (strand454 P b s r t j) = (τ w)^(p j).val * relay454 P b τ z s r t j := by
  rw [strand454, scale447, map_mul, edge453,edge333,insert331,MvPolynomial.eval₂Hom_X',
    Function.comp_apply,ev331,MvPolynomial.eval₂Hom_C,relay454]
  ring

theorem unit454 (s : Fin 2) (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ)
    (α M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
      shift384 P b C R T l - b*sensorF210 P b α l)))
    (hr : ∀ j, R s j = ‖τ (r j)‖) (ht : ∀ j, T j = ‖τ (t j)‖) (j : Fin N) :
    ‖relay454 P b τ z s r t j‖ = 1 := by
  have h : ‖z (some (pulse290 P b s j.succ))‖ =
      Real.exp (Real.log (‖τ (r j.castSucc)‖*‖τ (t j)‖) - Real.log ‖τ (r j.succ)‖) := by
    rw [hz]
    change Real.exp (targets384 C R T s j.succ - b*0) = _
    rw [targets384,Fin.cases_succ,mul_zero,sub_zero,hr,ht,hr]
  have he := inner384 (RingHom.id ℂ) (Units.map τ.toMonoidHom (r j.castSucc))
    (Units.map τ.toMonoidHom (t j)) (Units.map τ.toMonoidHom (r j.succ))
    (z (some (pulse290 P b s j.succ))) h
  rw [normal381,← map_mul,← map_inv] at he
  exact he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.relay454
#print axioms Erdos366.Skeleton.Neutral.strand454
#print axioms Erdos366.Skeleton.Neutral.rotated454
#print axioms Erdos366.Skeleton.Neutral.unit454
