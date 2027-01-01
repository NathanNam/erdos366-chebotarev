import J57Ideal
import J57Prepare
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)


theorem combine {L K W c δ d : ℝ} (hw : 0 ≤ W) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) :
    L * (K * (δ+d)) + W * (2*δ+c*d) ≤
    (L*K + W*(2+c)) * (δ+d) := by
  rw [add_mul (L*K),mul_assoc L,mul_assoc W]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hw
  nlinarith [mul_nonneg hc hδ]

/-- A uniform constant is chosen before the coefficient ring, all
polynomial choices, the tolerance, the phases and the inputs. -/
theorem chain_control (bs : List (Link ι n)) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {S : Type} [CommRing S] (σ : S →+* ℂ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      ∀ ps : Program ι n S, Prepared ρ T σ δ bs ps →
      ∀ z ∈ disk ρ, ∀ D : ℂ, ‖D‖ ≤ 1 →
      ∀ (a : ℕ → n → ℂ) (u : n → ℂ), Inputs H a u bs.length →
      Small (output σ z D a (star a) u ps - ideal ρ T z a u bs) (K * (δ + ‖D‖)) := by
  induction bs with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro S _ σ δ _ _ ps hp z _ D _ a u _ i
    cases ps with
    | nil => simp [output,ideal]
    | cons => exact False.elim hp
  | cons b bs ih =>
    obtain ⟨K,hK,hk⟩ := ih
    obtain ⟨H',hH',hb⟩ := bounded_ideal ρ T bs hH
    obtain ⟨V,c,hv,hc,hcb⟩ := coeff_bound ρ T b bs
    have h0 := hH.trans hH'
    refine ⟨(V + 2 * (Fintype.card n : ℝ) * (c+1))*K +
      3 * (Fintype.card n : ℝ)*H'*(2+c),by positivity,?_⟩
    intro S _ σ δ hδ hδ1 ps hp z hz D hd a u hin
    rcases ps with _ | ⟨⟨e,B⟩,ps⟩
    · exact False.elim hp
    obtain ⟨rfl,_,hclose,ht⟩ := hp
    have hlen : ps.length = bs.length := by
      simpa only [List.length_map] using congrArg List.length (prepared_edges ρ T ht)
    have herr := hk σ δ hδ hδ1 ps ht z hz D hd a u hin.tail
    have hs := hb z hz a u hin.tail
    have ha := weaken (hin.2 bs.length (Nat.lt_succ_self _)) hH'
    obtain ⟨hV,hB⟩ := hcb z hz
    have he := error_step hδ hδ1 hd h0 (by positivity) hv hc hB
      (hclose z hz) hV hs ha (small_star ha) herr
    rw [output,ideal,hlen]
    exact weaken he (combine (by positivity) hc hδ (norm_nonneg _))
end
end Erdos366.Chain
