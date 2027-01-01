import SK384Edge
import SK384Unit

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


open PowerPrice
variable {K X J I F : Type} [Field K] [Fintype I] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N) (b : ℝ)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₀" => noise298 P b
local notation "V₀" => aux342 P b F

theorem normalize384 (α : ℝ) (χ : ν₀ → F) (hχ : phases209 χ) (τ : F →+* ℂ)
    (z : Option ν₀ → ℂ) (M : ℝ) (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
      shift384 P b C R T l - b*sensorF210 P b α l))) (i : I) :
    let u := fun o => τ (lift209 χ o) * z o
    let φ := ev331 U₀ τ u
    let e := edge333 P b (ins331 (F:=F) U₀) i
    ∀ (r : Fin (N+1) → V₀ˣ) (t : Fin N → V₀ˣ),
    (∀ j, R i j = ‖φ (r j)‖) → (∀ j, T j = ‖φ (t j)‖) →
    ‖(Real.exp (-C i):ℂ)*φ (e 0*↑(r 0))‖ = 1 ∧
    ∀ j : Fin N, ‖φ (normal381 (r j.castSucc) (t j) (e j.succ*↑(r j.succ)))‖ = 1 := by
  intro u φ e r t hr ht
  have h (j) : ‖φ (e j)‖ = Real.exp (targets384 C R T i j) :=
    edge384 P b α χ hχ τ z M C R T hz i j
  constructor
  · apply start384
    rw [h,targets384,Fin.cases_zero,hr]
  · intro j
    apply inner384
    rw [h,targets384,Fin.cases_succ,hr,ht,hr]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normalize384
