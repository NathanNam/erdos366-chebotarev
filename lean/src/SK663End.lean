import SK662End
import SK659End
import SK384Edge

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

def edges663 : I → ℂ :=
  assemble662 hb (fun i => ev331 U₀ τ z (edge333 P b f₀ i 0))
    (fun j i => ev331 U₀ τ z (edge333 P b f₀ i j.succ))

def radii663 (C : D → ℝ) (R : D → Fin (bs.length+1) → ℝ) (T : Fin bs.length → ℝ) : I → ℝ :=
  assemble662 hb (fun i => targets384 C R T i 0) (fun j i => targets384 C R T i j.succ)

theorem torus663 {a m : ℝ} {C : D → ℝ} {R : D → Fin (bs.length+1) → ℝ} {T : Fin bs.length → ℝ}
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-m) (fun l => shift384 P b C R T l -
      b*sensorF210 P b a l))) :
    edges663 P b hb τ z ∈ Erdos366.Noise.torus (radii663 hb C R T) := by
  have he (i : D) (j : Fin (bs.length+1)) :
      ‖ev331 U₀ τ z (edge333 P b f₀ i j)‖ = Real.exp (targets384 C R T i j) := by
    rw [edge333,insert331,MvPolynomial.eval₂Hom_X',Function.comp_apply,hz]
    change Real.exp (targets384 C R T i j - b * 0) = _
    rw [mul_zero,sub_zero]
  intro k
  obtain ⟨q,rfl⟩ := hb.surjective k
  rw [edges663,radii663,label662,label662]
  cases q with
  | inl i => exact he i 0
  | inr q => exact he q.2 q.1.succ

theorem pulse663 (w η : F) (p : Fin bs.length → Fin N)
    (c : D → Fin (bs.length+1) → Fin 4) :
    edges663 P b hb τ (shell659 P b w η p c τ z) =
      phase653 hb (τ w) p * edges663 P b hb τ z := by
  funext k
  obtain ⟨q,rfl⟩ := hb.surjective k
  rw [edges663,edges663,Pi.mul_apply,label662,label662,at653]
  cases q with
  | inl i =>
    simp only [Sum.elim_inl,one_mul]
    exact head659 P b w η p c τ z i
  | inr q => exact edge659 P b w η p c τ z q.2 q.1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edges663
#print axioms Erdos366.Skeleton.Neutral.radii663
#print axioms Erdos366.Skeleton.Neutral.torus663
#print axioms Erdos366.Skeleton.Neutral.pulse663
