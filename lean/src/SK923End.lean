import SK922End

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


open Erdos366.Sim Erdos366.Change
open Matrix Finset Real Erdos366.Chain Erdos366.Noise Sensor WindowPrice PowerPrice Erdos366.Head
variable {I D X : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {ρ : I → ℝ} {e : D → I} (p : ℕ → D → ℝ) (α : ℝ)
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000

def middle923 (i : D) := -(log (p 0 i * exp (-2*α)))/2

theorem boundary923 (N : ℕ) (h₀ : ∀ i, 0 < p 0 i) (hn : ∀ i, 0 < p N i) :
    (∑ i, p N i)/2 + (∑ i, p 0 i * lossRate α) -
      ((∑ i, p 0 i * middle923 p α i) + ∑ i, p N i * log (tail (p N) i i).re) =
      (∑ i, head758 (p 0 i)) +
      (∑ i, p N i * (1 - log (p N i))/2) + (∑ i, p 0 i) * exp (-2*α)/2 := by
  rw [Finset.sum_div,Finset.sum_mul,Finset.sum_div]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [lossRate,middle923,log_mul (h₀ i).ne' (exp_pos _).ne', log_exp,head758,
    tail,diagonal_apply_eq,Complex.ofReal_re,log_sqrt (hn i).le]
  ring

variable [Fintype X] (x : ℕ → X → D → ℂ)

def net923 (hb : Function.Bijective (Erdos366.Affine.label bs e)) (ρ : I → ℝ) :=
  ((∑ i, p bs.length i) + 2 * ((signals (fun a j => x j a) 0 (nodeKey bs e)
    (nodeKey_injective bs e hb) bs).map nodeB).sum) / 2 -
    (∑ i, ∑ j : Fin (bs.length+1), p j.val i * track691 bs e ρ i j) +
    (∑ i, p 0 i * lossRate α)

theorem exact923 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (h₀ : ∀ i, 0 < p 0 i) (hn : ∀ i, 0 < p bs.length i)
    (hx : ∀ i, ρ (e i) = middle923 p α i + log (inlet (tail (p bs.length)) bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) = log ((bs.get j).U i i).re +
        log (inlet (tail (p bs.length)) (bs.drop (j.val+1)) i i).re) :
    net923 p α x hb ρ =
      ((∑ i, p bs.length i) * (1-eulerMascheroniConstant)/2) + (∑ i, p 0 i)*exp (-2*α)/2 +
      ∑ j : Fin bs.length, (tax807 (p j.val) (p (j.val+1)) (bs.get j) +
        charge746 (bs.get j) (x j.rev.val)) := by
  rw [net923,cost746,add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    total922 p _ _ hx hy]
  have h₁ := boundary923 p α bs.length h₀ hn
  have h₂ := split922 p bs.length
  simp only [Pi.zero_apply,sub_zero,tax807,sum_add_distrib,sum_sub_distrib] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.middle923
#print axioms Erdos366.Skeleton.Neutral.boundary923
#print axioms Erdos366.Skeleton.Neutral.net923
#print axioms Erdos366.Skeleton.Neutral.exact923
