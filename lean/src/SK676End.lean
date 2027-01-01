import SK666End
import SK443End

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

open Gauss PowerPrice WindowPrice Erdos366.Chain
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (R : Rig F (P.Assign b) P.Term)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)

open scoped ComplexConjugate
variable [CharZero F] [IsAlgClosed F]
    (ι a : K →+* F) (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)

def index676 (i : D) (j : Fin bs.length) : ↥(unitSet302 U₀) :=
  ⟨some (.inl ⟨i,j.castSucc,some (P.core i)⟩),
    member443 (mem432 P b i j.castSucc (P.core i))⟩

def dual676 (x : P.Assign b) (j : Fin bs.length) (i : D) : V₀ :=
  MvPolynomial.C (a ((P.win i).x (x.1 (P.page i j)) : K)) +
    MvPolynomial.C (Seed.value F (x.2 ⟨i,j.castSucc,P.core i⟩))⁻¹ *
      MvPolynomial.X (.inr (index676 P b i j))

def reverse676 (x : P.Assign b) (j : ℕ) (i : D) : V₀ :=
  if h : j < bs.length then dual676 P b a x (Fin.rev ⟨j,h⟩) i else 0

theorem integral676 (x : P.Assign b) (j : Fin bs.length) (i : D) :
    dual676 P b a x j i ∈ intPoly _ F :=
  add_mem (intPoly_C (((P.win i).x (x.1 (P.page i j))).prop.map a.toIntAlgHom))
    (mul_mem (intPoly_C (inverse443 b F _)) (intPoly_X _))

variable [Fintype J]

theorem star676 (H : ℝ) (x : P.Assign b)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (ha : ∀ k, τ (a k) = conj (τ (ι k)))
    (hz : ∀ i (j : Fin bs.length),
      ‖z (some (.inl ⟨i,j.castSucc,some (P.core i)⟩))‖ = 1) :
    (fun j => ev331 U₀ τ z ∘ reverse676 P b a x j) = star (rows664 P b τ z ι H x) := by
  funext j i
  simp only [Pi.star_apply,Function.comp_apply,reverse676,rows664]
  by_cases hj : j < bs.length
  · rw [dite_eq_left hj,dite_eq_left hj]
    let k : Fin bs.length := (⟨j,hj⟩ : Fin bs.length).rev
    have hv : reading664 P b τ z ι H x k.castSucc i =
        τ (ι ((P.win i).x (x.1 (P.page i k)) : K)) +
        z (some (.inl ⟨i,k.castSucc,some (P.core i)⟩)) *
          τ (Seed.value F (x.2 ⟨i,k.castSucc,P.core i⟩)) := by
      rw [reading664,local333,Finset.sum_eq_single (P.core i)
        (fun l _ h => (h (core664 P hs i l)).elim) (by simp)]
      rw [map_add,map_mul,insert331,insert331,insert331,MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X',Function.comp_apply,MvPolynomial.eval₂Hom_C]
      simp [WindowPrice.Mux.rig,WindowPrice.Mux.coefficient,WindowPrice.Mux.carrier,hd]
    change ev331 U₀ τ z (dual676 P b a x k i) = conj (reading664 P b τ z ι H x k.castSucc i)
    rw [hv,dual676,map_add,map_mul,ev331,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',map_inv₀,ha,map_add,map_mul,
      Complex.inv_eq_conj (Seed.norm_embedding_value F τ _)]
    change _ + _ * (z (some (.inl ⟨i,k.castSucc,some (P.core i)⟩)))⁻¹ = _
    rw [Complex.inv_eq_conj (hz i k),mul_comm]
  · simp [hj]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.index676
#print axioms Erdos366.Skeleton.Neutral.dual676
#print axioms Erdos366.Skeleton.Neutral.reverse676
#print axioms Erdos366.Skeleton.Neutral.integral676
#print axioms Erdos366.Skeleton.Neutral.star676
