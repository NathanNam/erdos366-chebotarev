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

theorem controls670 {A : ℝ} (h : 0 ≤ A) :
    ∃ H, 0 ≤ H ∧ (∀ i j, ‖rows669 ρ e C (inlet T bs) i j‖ ≤ H) ∧
      ∀ z ∈ disk ρ, Small (z ∘ e) H ∧ Small (first669 ρ T bs e μ C z) H ∧
      (∀ i j, ‖second669 ρ T bs e μ C z i j‖ ≤ H) ∧
      ∀ a u, Inputs A a u bs.length → Small (ideal ρ T z a u bs) H := by
  choose H hH using fun c : ℝ => controls ρ T bs e μ c h
  obtain ⟨Y,hY⟩ := column_upper (fun i => H (C i))
  obtain ⟨Z,hZ⟩ := column_upper (fun q : D × D => H ((C q.1+C q.2)/2))
  let M := max (H 0) (max Y Z)
  have h0 : H 0 ≤ M := le_max_left _ _
  have hy (i : D) : H (C i) ≤ M := le_max_of_le_right (le_max_of_le_left (hY i))
  have hz (i j : D) : H ((C i+C j)/2) ≤ M := le_max_of_le_right (le_max_of_le_right (hZ (i,j)))
  refine ⟨M,(hH 0).1.trans h0,fun i j => ((hH (C i)).2.1 i j).trans (hy i),?_⟩
  intro z ht
  have hg (c : ℝ) := (hH c).2.2 z ht
  refine ⟨fun i => ((hg 0).1 i).trans h0,fun i => ((hg (C i)).2.1 i).trans (hy i),
    fun i j => ((hg ((C i+C j)/2)).2.2.1 i j).trans (hz i j),?_⟩
  exact fun a u hi i => ((hg 0).2.2.2 a u hi i).trans h0

theorem stable670 (ha : Aligned ρ T bs) {A ε : ℝ} (h : 0 ≤ A) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ z ∈ disk ρ, ∀ a u, Inputs A a u bs.length → ∀ d : ℂ, ‖d‖ ≤ δ →
      ∀ (B : Matrix D D ℂ) (q r : D → ℂ) (Z : Matrix D D ℂ),
      (∀ i j, ‖B i j - rows669 ρ e C (inlet T bs) i j‖ ≤ δ) →
      Small (q - ideal ρ T z a u bs) δ → Small (r - first669 ρ T bs e μ C z) δ →
      (∀ i j, ‖Z i j - second669 ρ T bs e μ C z i j‖ ≤ δ) →
      let t := state ρ T bs e μ z a u
      (∀ i, ‖valueY (z ∘ e) B q r d i - (Real.exp (C i) : ℂ) * t.W i‖ < ε) ∧
      (∀ i j, ‖valueZ Z d i j - (Real.exp (C i+C j) : ℂ) * t.X i j‖ < ε) := by
  obtain ⟨H,hH,hb,hu⟩ := controls670 ρ T bs e μ C h
  let K := max (Erdos366.Head.price (Fintype.card D) H) (2+H)
  have hk : 0 ≤ K := le_max_of_le_right (by positivity)
  obtain ⟨δ,hδ,h1,hkδ⟩ := tolerance hk he
  have hK : K * δ < ε := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) hk) hkδ
  refine ⟨δ,hδ,h1,?_⟩
  intro z hz a u hi d hd B q r Z hB hq hr hZ t
  obtain ⟨hv,hR,ht,hs⟩ := hu z hz
  have hy := valueY_error hδ.le h1 hd hH hv hb (hs a u hi) hR hB hq hr
  have hZ' := valueZ_error h1 hd hH ht hZ
  rw [← scale669 ρ T bs e μ C ha hz a u] at hy
  constructor
  · exact fun i => (hy i).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le) hK)
  · intro i j
    dsimp only [t]
    rw [scalePair669]
    exact (hZ' i j).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) hK)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.controls670
#print axioms Erdos366.Skeleton.Neutral.stable670
