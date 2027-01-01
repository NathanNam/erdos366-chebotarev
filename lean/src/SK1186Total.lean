import SK923End
import SK1138End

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
open Matrix Finset Real Erdos366.Chain Erdos366.Noise Erdos366.Head WindowPrice
open scoped BigOperators
set_option maxHeartbeats 7400000
set_option maxRecDepth 89000
variable {D I X : Type} [Fintype D] [DecidableEq D] [Fintype X]
    {bs : List (Link I D)} {e : D → I} (p : ℕ → D → ℝ) (C₀ : ℝ)

theorem ends1186 (N : ℕ) (hn : ∀ i, 0 < p N i) :
    (∑ i, p N i)/2 + (∑ i, p 0 i * (C₀ + (Real.log (p 0 i) - eulerMascheroniConstant)/2)) -
      ((∑ i, p 0 i * C₀) + ∑ i, p N i * Real.log (tail (p N) i i).re) =
      (∑ i, head758 (p 0 i)) + (∑ i, p N i * (1 - Real.log (p N i))/2) := by
  rw [Finset.sum_div]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [head758,tail,diagonal_apply_eq,Complex.ofReal_re,log_sqrt (hn i).le]
  ring

variable {ρ : I → ℝ} (x : X → ℕ → D → ℂ) (μ : ℕ → D → ℂ)
theorem exact1186 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hn : ∀ i, 0 < p bs.length i)
    (hx : ∀ i, ρ (e i) = C₀ + log (inlet (tail (p bs.length)) bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) = log ((bs.get j).U i i).re +
        log (inlet (tail (p bs.length)) (bs.drop (j.val+1)) i i).re) :
    target1138 bs (p bs.length) x μ (nodeKey bs e) (nodeKey_injective bs e hb) / 2 -
      (∑ i, ∑ j : Fin (bs.length+1), p j.val i * track691 bs e ρ i j) +
      (∑ i, p 0 i * (C₀ + (log (p 0 i) - eulerMascheroniConstant)/2)) =
      (∑ j : Fin bs.length, (charge746 (bs.get j) (fun a => x a j.rev.val - μ j.rev.val) +
        tax807 (p j.val) (p (j.val+1)) (bs.get j))) +
      (1-eulerMascheroniConstant)*(∑ i, p bs.length i)/2 := by
  rw [target1138,cost746,add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    total922 p (fun _ => C₀) _ hx hy]
  have h₁ := ends1186 p C₀ bs.length hn
  have h₂ := split922 p bs.length
  simp only [tax807,sum_add_distrib,sum_sub_distrib] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ends1186
#print axioms Erdos366.Skeleton.Neutral.exact1186
