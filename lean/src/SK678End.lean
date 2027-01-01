import SK677End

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

open Matrix Erdos366.Head
variable {L : Type} [CommRing L] (ψ : L →+* F)
local notation "s₀" => (RingHom.comp (MvPolynomial.C : F →+* V₀) ψ)

omit [Fintype I] [CharZero F] [IsAlgClosed F] [Fintype J] in
theorem eval678 (p : MvPolynomial I L) :
    ev₀ (MvPolynomial.eval₂ s₀ (coords675 P b hb) p) =
      MvPolynomial.eval₂ (τ.comp ψ) (edges663 P b hb τ z) p := by
  rw [MvPolynomial.eval₂_comp_left,coeff677,pulses677]

omit [Fintype I] in
theorem vector678 (ps : Program I D L) (B : Matrix D D L) (r : D → MvPolynomial I L)
    (H : ℝ) (x : P.Assign b)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (ha : ∀ k, τ (a k) = star (τ (ι k)))
    (hz : ∀ i (j : Fin bs.length),
      ‖z (some (.inl ⟨i,j.castSucc,some (P.core i)⟩))‖ = 1) :
    let v := edges663 P b hb τ z
    let y := rows664 P b τ z ι H x
    let u := reading664 P b τ z ι H x (Fin.last bs.length)
    let q := Erdos366.Chain.output (τ.comp ψ) v (z none) y (star y) u ps
    ev₀ ∘ raw677 P b hb ι a ψ ps B r H x =
      valueY (v ∘ e) (B.map (τ.comp ψ)) q (MvPolynomial.eval₂ (τ.comp ψ) v ∘ r) (z none) := by
  intro v y u q
  have hB : (B.map s₀).map ev₀ = B.map (τ.comp ψ) := by
    ext i j
    exact DFunLike.congr_fun (coeff677 P b τ z ψ) (B i j)
  have hr : ev₀ ∘ (MvPolynomial.eval₂ s₀ (coords675 P b hb) ∘ r) =
      MvPolynomial.eval₂ (τ.comp ψ) v ∘ r := funext fun i => eval678 P b hb τ z ψ (r i)
  have hu : ev₀ ∘ final675 P b (P.rig ι 1 H true b) x = u := rfl
  simp only [raw677]
  rw [lineMap674,hB,hr,hu,gate677,coeff677,pulses677,locals677,star676 P b ι a τ z H x hs hd ha hz]
  funext i
  simp only [line674,valueY,Pi.add_apply,Pi.smul_apply,mulVec_diagonal,smul_eq_mul,
    Function.comp_apply]
  rfl

def matrix678 (Z : Matrix D D (MvPolynomial I L)) : Matrix D D V₀ :=
  diff331 (F:=F) U₀ • Z.map (MvPolynomial.eval₂ s₀ (coords675 P b hb))

omit [Fintype I] [CharZero F] [IsAlgClosed F] [Fintype J] in
theorem tensor678 (Z : Matrix D D (MvPolynomial I L)) :
    (matrix678 P b hb ψ Z).map ev₀ =
      valueZ (Z.map (MvPolynomial.eval₂ (τ.comp ψ) (edges663 P b hb τ z))) (z none) := by
  ext i j
  simp only [matrix678,valueZ,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,
    delta331,eval678]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.eval678
#print axioms Erdos366.Skeleton.Neutral.vector678
#print axioms Erdos366.Skeleton.Neutral.matrix678
#print axioms Erdos366.Skeleton.Neutral.tensor678
