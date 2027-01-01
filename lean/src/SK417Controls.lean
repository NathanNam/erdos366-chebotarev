import SK416Integral
import SK413End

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


open Erdos366.Prices.Cut Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
  {F B : Type} [Field F] [Field B] (R : Rig F (P.Assign b) P.Term)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000

def fixed417 (d : F) (V : Data382 V₀ N) : Prop :=
  (∀ i, cleared416 U₀ d (V.c i) ∧ cleared416 U₀ d (V.C i) ∧
        cleared416 U₀ d (V.H i) ∧ cleared416 U₀ d (V.B i) ∧
        cleared416 U₀ d (V.t i) ∧ cleared416 U₀ d (↑(V.t i)⁻¹:V₀)) ∧
  (∀ j, cleared416 U₀ d (V.r j) ∧ cleared416 U₀ d (↑(V.r j)⁻¹:V₀) ∧
        cleared416 U₀ d (V.s j) ∧ cleared416 U₀ d (↑(V.s j)⁻¹:V₀))

theorem old417 (d : F) (V : Data382 V₀ N) (h : fixed417 P b d V) :
    controls400 P b V := by
  intro i
  obtain ⟨hc,hC,hH,hB,_⟩ := h.1 i
  exact ⟨supported416 U₀ hc,supported416 U₀ hC,supported416 U₀ hH,supported416 U₀ hB⟩

def output417 (n : ℕ) (V : P.Assign b → Data382 V₀ N) (i : Fin 2) (x : P.Assign b) : V₀ :=
  line382 (pair382 P b R f₀ n (MvPolynomial.X (Sum.inl none)) x (V x)) i

theorem noise417 {I : Type} [Fintype I] (Q : WindowPrice.Mux K A J I N)
    (b : ℝ) (v : AbsoluteValue B ℝ) (σ : F →+* B)
    (z : Option (Var (Q.Assign b) Q.Term) → B)
    (hz : ∀ i ∈ noise298 Q b, v (z (some i)) = 1)
    (i : I) (j : Fin (N+1)) (l : Q.Piece i) :
    v (ev331 (noise298 Q b) σ z (ins331 (noise298 Q b)
      (MvPolynomial.X (.inl ⟨i,j,some l⟩)))) ≤ 1 := by
  rw [insert331,MvPolynomial.eval₂Hom_X',Function.comp_apply]
  exact (hz _ (Finset.mem_image.mpr ⟨⟨i,j,l⟩,Finset.mem_univ _,rfl⟩)).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed417
#print axioms Erdos366.Skeleton.Neutral.old417
#print axioms Erdos366.Skeleton.Neutral.output417
#print axioms Erdos366.Skeleton.Neutral.noise417
