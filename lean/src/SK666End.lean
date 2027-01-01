import SK663End
import SK664End
import SK665End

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

variable [CharZero F] [IsAlgClosed F] [Fintype J] [Fintype I] (ι : K →+* F)

def measured666 (H : ℝ) (x : P.Assign b) (ρ : I → ℝ)
    (L : Matrix D D ℂ) (μ : ℕ → D → ℂ) :=
  Erdos366.Head.state ρ L bs e μ (edges663 P b hb τ z)
    (rows664 P b τ z ι H x) (reading664 P b τ z ι H x (Fin.last bs.length))

theorem identify666 (H : ℝ) (x : P.Assign b) (ρ : I → ℝ)
    (L : Matrix D D ℂ) (μ : ℕ → D → ℂ)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (w η : F) (p : Fin bs.length → Fin N) (c : I → Fin 4) :
    let v := fun t => multipliers665 P b hb τ z x t * τ (η^(c t).val)
    measured666 P b hb τ (shell659 P b w η p (code662 bs e c) τ z) ι H x ρ L μ =
      Erdos366.Head.state ρ L bs e μ
        (phase653 hb (τ w) p * edges663 P b hb τ z)
        (fun j => signals664 P (τ.comp ι) x.1 j + v ∘ nodeKey bs e j) (v ∘ e) := by
  intro v
  let t := shell659 P b w η p (code662 bs e c) τ z
  have ht : reading664 P b τ t ι H x (Fin.last bs.length) = v ∘ e := by
    funext i
    have hu := factor665 P b hb τ z x η c i (Fin.last bs.length)
    rw [tail662] at hu
    exact (tail660 P b w η p (code662 bs e c) τ z ι H i x
      (core664 P hs i) (hd i)).trans hu.symm
  rw [measured666,pulse663,ht]
  apply state664
  intro j hj
  funext i
  let q : Fin bs.length := ⟨j,hj⟩
  have hu := factor665 P b hb τ z x η c i q.rev.castSucc
  rw [page662] at hu
  exact (page664 P b τ z ι H x w η p (code662 bs e c) hs hd q i).trans
    (congrArg (signals664 P (τ.comp ι) x.1 j i + ·) hu.symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.measured666
#print axioms Erdos366.Skeleton.Neutral.identify666
