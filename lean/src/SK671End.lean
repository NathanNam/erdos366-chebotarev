import SK669End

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


open Erdos366.Noise Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Change
open scoped Matrix.Norms.L2Operator
variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I]
    (ρ : I → ℝ) (T : Matrix D D ℂ) (bs : List (Erdos366.Chain.Link I D))
    (e : D → I) (μ : ℕ → D → ℂ) (C : D → ℝ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 21000

variable {R : Type} [CommRing R]

theorem cover671 (σ : R →+* ℂ) (hd : DenseRange σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : D → MvPolynomial I R) (Z : Matrix D D (MvPolynomial I R)),
    (∀ i, MvPolynomial.constantCoeff (r i) = 0) ∧
    (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
    ∀ z ∈ disk ρ,
      (∀ i, ‖MvPolynomial.eval₂ σ z (r i) - first669 ρ T bs e μ C z i‖ < δ) ∧
      (∀ i j, ‖MvPolynomial.eval₂ σ z (Z i j) - second669 ρ T bs e μ C z i j‖ < δ) := by
  choose r Z h using fun c : ℝ => Erdos366.Head.cover ρ T bs e μ c σ hd hδ
  let W := Matrix.of fun i j => Z ((C i+C j)/2) i j
  have hw : W.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [W,Matrix.of_apply]
    rw [add_comm (C j) (C i)]
    exact (h ((C i+C j)/2)).2.2.1.apply i j
  refine ⟨fun i => r (C i) i,W,fun i => (h (C i)).1 i,fun i j => (h ((C i+C j)/2)).2.1 i j,hw,?_⟩
  intro z hz
  exact ⟨fun i => ((h (C i)).2.2.2 z hz).1 i,
    fun i j => ((h ((C i+C j)/2)).2.2.2 z hz).2 i j⟩

theorem head671 (σ : R →+* ℂ) (hd : DenseRange σ) {δ : ℝ} (hδ : 0 < δ)
    (l : D → ℝ) (hi : Function.Injective l)
    (ho : ∀ i j, inlet T bs i j ≠ 0 → l j ≤ l i)
    (hs : ∀ i, (Real.exp (ρ (e i)) : ℂ) = (Real.exp (C i) : ℂ) * inlet T bs i i) :
    ∃ (B : Matrix D D R) (r : D → MvPolynomial I R) (Z : Matrix D D (MvPolynomial I R)),
    Erdos366.Head.ordered l B ∧
    (∀ i j, ‖σ (B i j) - rows669 ρ e C (inlet T bs) i j‖ < δ) ∧
    (∀ i, MvPolynomial.constantCoeff (r i) = 0) ∧
    (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
    ∀ z ∈ disk ρ,
      (∀ i, ‖MvPolynomial.eval₂ σ z (r i) - first669 ρ T bs e μ C z i‖ < δ) ∧
      (∀ i j, ‖MvPolynomial.eval₂ σ z (Z i j) - second669 ρ T bs e μ C z i j‖ < δ) := by
  obtain ⟨B,hB,hb⟩ := Erdos366.Head.choose_rows l σ hd (lower669 ρ e C (inlet T bs) l hi ho hs) hδ
  obtain ⟨r,Z,hr,hZ,hS,h⟩ := cover671 ρ T bs e μ C σ hd hδ
  exact ⟨B,r,Z,hB,hb,hr,hZ,hS,h⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cover671
#print axioms Erdos366.Skeleton.Neutral.head671
