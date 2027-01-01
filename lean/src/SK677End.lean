import SK675End
import SK676End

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

variable [CharZero F] [IsAlgClosed F] [Fintype J] [Fintype I]
    (ι a : K →+* F) (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "ev₀" => ev331 U₀ τ z

omit [Fintype I] [CharZero F] [IsAlgClosed F] [Fintype J] in
theorem pulses677 :
    ev₀ ∘ coords675 P b hb = edges663 P b hb τ z := by
  funext k
  obtain ⟨q,rfl⟩ := hb.surjective k
  rw [Function.comp_apply,coords675,edges663,label662,label662]
  cases q <;> rfl

omit [Fintype I] in
theorem locals677 (H : ℝ) (x : P.Assign b) :
    (fun j => ev₀ ∘ live675 P b (P.rig ι 1 H true b) x j) = rows664 P b τ z ι H x := by
  funext j i
  rw [Function.comp_apply,live675,rows664]
  by_cases h : j < bs.length
  · simp only [dite_eq_left h]
    rfl
  · simp only [dite_eq_right h,map_zero,Pi.zero_apply]

omit [Fintype I] [CharZero F] [IsAlgClosed F] [Fintype J] in
theorem gate677 : ev₀ D₀ = z none := by
  rw [ev331,MvPolynomial.eval₂Hom_X']
  rfl

variable {L : Type} [CommRing L] (ψ : L →+* F)
local notation "s₀" => (RingHom.comp (MvPolynomial.C : F →+* V₀) ψ)

omit [Fintype I] [CharZero F] [IsAlgClosed F] [Fintype J] in
theorem coeff677 : (ev₀).comp s₀ = τ.comp ψ := by
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,ev331,MvPolynomial.eval₂Hom_C]

def raw677 (ps : Program I D L) (B : Matrix D D L) (r : D → MvPolynomial I L)
    (H : ℝ) (x : P.Assign b) : D → V₀ :=
  let v := coords675 (F:=F) P b hb
  line674 s₀ v D₀ (live675 P b (P.rig ι 1 H true b) x) (reverse676 P b a x)
    (final675 P b (P.rig ι 1 H true b) x) ps e (B.map s₀) (MvPolynomial.eval₂ s₀ v ∘ r)

omit [Fintype I] in
theorem rawAnchor677 (ps : Program I D L) (hp : ps.map Prod.fst = bs.map Link.e)
    (B : Matrix D D L) (r : D → MvPolynomial I L) (H : ℝ) (x : P.Assign b) (i : D) :
    diff331 U₀ ∣ raw677 P b hb ι a ψ ps B r H x i -
      f₀ (bind290 (route290 P b) (signal250 (P.rig ι 1 H true b) x i)) :=
  anchor675 P b (P.rig ι 1 H true b) hb s₀ ps hp x (reverse676 P b a x)
    (B.map s₀) (MvPolynomial.eval₂ s₀ (coords675 P b hb) ∘ r) i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pulses677
#print axioms Erdos366.Skeleton.Neutral.locals677
#print axioms Erdos366.Skeleton.Neutral.gate677
#print axioms Erdos366.Skeleton.Neutral.coeff677
#print axioms Erdos366.Skeleton.Neutral.raw677
#print axioms Erdos366.Skeleton.Neutral.rawAnchor677
