import SK660End
import SK662End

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


open Erdos366.Sim
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

open Gauss PowerPrice Finset WindowPrice Erdos366.Change
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀

variable [CharZero F] [IsAlgClosed F]

def multipliers665 (x : P.Assign b) : I → ℂ :=
  pack662 hb (unit660 P b τ z x)

theorem unit665 {a m : ℝ} {C : D → ℝ} {R : D → Fin (bs.length+1) → ℝ} {T : Fin bs.length → ℝ}
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-m) (fun l => shift384 P b C R T l -
      b*sensorF210 P b a l))) (x : P.Assign b) (r : I) :
    ‖multipliers665 P b hb τ z x r‖ = 1 := by
  obtain ⟨q,rfl⟩ := hb.surjective r
  rw [multipliers665,pack662,label662]
  cases q with
  | inl i => exact modulus660 P b τ z hz x i (Fin.last bs.length)
  | inr q => exact modulus660 P b τ z hz x q.2 q.1.rev.castSucc

theorem factor665 (x : P.Assign b) (η : F) (c : I → Fin 4)
    (i : D) (j : Fin (bs.length+1)) :
    code662 bs e (fun t => multipliers665 P b hb τ z x t * τ (η^(c t).val)) i j =
      unit660 P b τ z x i j * τ (η^(code662 bs e c i j).val) := by
  have hu := congrFun (congrFun (unpack662 hb (unit660 P b τ z x)) i) j
  rw [← hu]
  unfold multipliers665
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [tail662]
  · simp only [code662,Fin.lastCases_castSucc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.multipliers665
#print axioms Erdos366.Skeleton.Neutral.unit665
#print axioms Erdos366.Skeleton.Neutral.factor665
