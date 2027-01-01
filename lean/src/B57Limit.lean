import B57Cover
import B57Row
import B57Error
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
  (bs : List (Link ι n)) (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)


def Controls (H₀ H : ℝ) : Prop :=
  0 ≤ H ∧ (∀ i j, ‖normalized ρ e c (inlet T bs) i j‖ ≤ H) ∧
  ∀ z ∈ disk ρ, Small (z ∘ e) H ∧ Small (offset ρ T bs e μ c z) H ∧
    (∀ i j, ‖tensor ρ T bs e μ c z i j‖ ≤ H) ∧
    ∀ a u, Inputs H₀ a u bs.length → Small (ideal ρ T z a u bs) H

theorem controls {H₀ : ℝ} (h : 0 ≤ H₀) :
    ∃ H, Controls ρ T bs e μ c H₀ H := by
  obtain ⟨A,ha,ht⟩ := target_bound ρ T bs e μ c
  obtain ⟨B,_,hb⟩ := bounded_ideal ρ T bs h
  obtain ⟨C,hc⟩ := column_upper (fun i => Real.exp (ρ (e i)))
  obtain ⟨F,hf⟩ := column_upper (fun p : n × n => ‖normalized ρ e c (inlet T bs) p.1 p.2‖)
  let H := max (max A B) (max C F)
  have hA : A ≤ H := le_max_of_le_left (le_max_left _ _)
  have hB : B ≤ H := le_max_of_le_left (le_max_right _ _)
  have hC : C ≤ H := le_max_of_le_right (le_max_left _ _)
  have hF : F ≤ H := le_max_of_le_right (le_max_right _ _)
  refine ⟨H,ha.trans hA,fun i j => (hf (i,j)).trans hF,?_⟩
  intro z hz
  refine ⟨?_,weaken (ht z hz).1 hA,fun i j => ((ht z hz).2 i j).trans hA,
    fun a u hi => weaken (hb z hz a u hi) hB⟩
  intro i
  have hi := hz (e i) (Set.mem_univ _)
  rw [Metric.mem_closedBall,dist_zero_right] at hi
  exact (hi.trans (hc i)).trans hC

theorem scaled (ha : Aligned ρ T bs) {z : ι → ℂ} (hz : z ∈ disk ρ)
    (a : ℕ → n → ℂ) (u : n → ℂ) :
    (Real.exp c : ℂ) • (state ρ T bs e μ z a u).W =
      diagonal (z ∘ e) *ᵥ (ideal ρ T z a u bs +
        normalized ρ e c (inlet T bs) *ᵥ ideal ρ T z a u bs) + offset ρ T bs e μ c z := by
  rw [restore,← row_identity,exact_chain ρ T ha hz,
    mulVec_mulVec _ (inlet T bs) (inlet T bs)⁻¹,mul_nonsing_inv _ (inlet_unit ρ T ha),one_mulVec]

def Near (ε : ℝ) (z : ι → ℂ) (a : ℕ → n → ℂ) (u y : n → ℂ) (Z : Matrix n n ℂ) : Prop :=
  (∀ i, ‖y i - ((Real.exp c : ℂ) • (state ρ T bs e μ z a u).W) i‖ < ε) ∧
  (∀ i j, ‖Z i j - ((Real.exp (2*c) : ℂ) • (state ρ T bs e μ z a u).X) i j‖ < ε)

def Stable (H₀ ε δ : ℝ) : Prop :=
  ∀ z ∈ disk ρ, ∀ a u, Inputs H₀ a u bs.length → ∀ D : ℂ, ‖D‖ ≤ δ →
    ∀ (B : Matrix n n ℂ) (q r : n → ℂ) (Z : Matrix n n ℂ),
    (∀ i j, ‖B i j - normalized ρ e c (inlet T bs) i j‖ ≤ δ) →
    Small (q - ideal ρ T z a u bs) δ → Small (r - offset ρ T bs e μ c z) δ →
    (∀ i j, ‖Z i j - tensor ρ T bs e μ c z i j‖ ≤ δ) →
    Near ρ T bs e μ c ε z a u (valueY (z ∘ e) B q r D) (valueZ Z D)

/-- A single tolerance works for both components at every point of the closed
polydisk, before the positive edges are approximated. -/
theorem stable (ha : Aligned ρ T bs) {H₀ ε : ℝ} (h : 0 ≤ H₀) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Stable ρ T bs e μ c H₀ ε δ := by
  obtain ⟨H,hH,hb,hu⟩ := controls ρ T bs e μ c h
  let K := max (price (Fintype.card n) H) (2+H)
  have hk : 0 ≤ K := le_max_of_le_right (by positivity)
  obtain ⟨δ,hδ,h1,hkδ⟩ := tolerance hk he
  have small : K * δ < ε := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) hk) hkδ
  refine ⟨δ,hδ,h1,?_⟩
  intro z hz a u hi D hd B q r Z hB hq hr hZ
  obtain ⟨hv,hR,ht,hs⟩ := hu z hz
  have hy := valueY_error hδ.le h1 hd hH hv hb (hs a u hi) hR hB hq hr
  have ht' := valueZ_error h1 hd hH ht hZ
  unfold Near
  rw [scaled ρ T bs e μ c ha hz,restore_X]
  exact ⟨fun i => (hy i).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le) small),
    fun i j => (ht' i j).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) small)⟩
end
end Erdos366.Head
