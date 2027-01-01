import SK759End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise Sensor WindowPrice PowerPrice
variable {I D X J K : Type} [Fintype D] [DecidableEq D] [Field K]
    {bs : List (Link I D)} {e : D → I} {ρ : I → ℝ} {A : Env X}
    (P : Mux K A J D bs.length) (α : ℝ)
local notation "p₀" => (fun k : D => mass745 P k (List.length bs))
set_option maxHeartbeats 3400000
set_option maxRecDepth 23000

def tax807 (p q : D → ℝ) (b : Link I D) :=
  (∑ i, (head758 (p i) - head758 (q i))) -
    ∑ i, (p i * log (b.L i i).re + q i * log (b.U i i).re)

theorem split807 :
    (∑ i, head758 (P.weight i)) + (∑ i, p₀ i * (1-log (p₀ i))/2) =
      ((∑ i, p₀ i) * (1-eulerMascheroniConstant)/2) +
      ∑ j : Fin bs.length, ∑ i,
        (head758 (mass745 P i j.val) - head758 (mass745 P i (j.val+1))) := by
  rw [sum_comm,sum_mul,sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [telescoping759 (fun j => head758 (mass745 P i j))]
  simp only [head758,mass745,pow_zero,mul_one]
  ring

variable [Fintype X] [Fintype J]
theorem exact807 (φ : K →+* ℂ) (μ : ℕ → D → ℂ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hx : ∀ i, ρ (e i) = center692 P α i + log (inlet (tail p₀) bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) =
      log ((bs.get j).U i i).re + log (inlet (tail p₀) (bs.drop (j.val+1)) i i).re) :
    price668 P hb φ p₀ μ / 2 - debit691 P (track691 bs e ρ) + (∑ i, P.weight i * lossRate α) =
      ((∑ i, p₀ i) * (1-eulerMascheroniConstant)/2) + (∑ i, P.weight i)*exp (-2*α)/2 +
      ∑ j : Fin bs.length, (tax807 (fun i => mass745 P i j.val)
        (fun i => mass745 P i (j.val+1)) (bs.get j) +
        charge746 (bs.get j) (fun u => signals664 P φ u j.rev.val - μ j.rev.val)) := by
  rw [price668,cost746,add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    total745 P _ _ hx hy]
  have h₁ := boundary749 P α
  have h₂ := split807 P
  simp only [tax807,sum_add_distrib,sum_sub_distrib,head758] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tax807
#print axioms Erdos366.Skeleton.Neutral.split807
#print axioms Erdos366.Skeleton.Neutral.exact807
