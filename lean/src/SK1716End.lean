import SK1699End
import SK1665End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 720000
set_option maxRecDepth 15500
omit [IsGalois ℚ E]
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem paid1716 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (l : ℕ)
    (q : Factors1493 D₀ pr G) (H e ε η Δ : ℝ) (savings : U₀ → ℝ) :
    let t := restrictTo D₀ q.p (reduced1633 d Y₀)
    let b := H/(2*(G:ℝ)^2)
    let z := (Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)
    let u := fun i : cells229 t U₀ =>
      q.p.out.mass*(b * (q.width l i.1.1 + (Module.finrank ℚ E:ℝ) *
        Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
          (reduced1633 d Y₀ i.1.2)) + z) - savings i.1.2)
    (∑ i, savings i) = (Δ / (G:ℝ)^2) / 2 →
    (e+e)/normalizer t ≤ (Fintype.card U₀:ℝ)*(G:ℝ)^(-2:ℝ)/2 →
    ε/normalizer t ≤ (Fintype.card (Alphabet d ⊕ Y₀):ℝ)*(G:ℝ)^(-2:ℝ)/4 →
    b*(Fintype.card U₀:ℝ)*z + (Fintype.card U₀:ℝ)*(G:ℝ)^(-2:ℝ)/2 +
      (Fintype.card (Alphabet d ⊕ Y₀):ℝ)*(G:ℝ)^(-2:ℝ)/4 ≤ η/2 →
    ((∑ i, u i)+(e+e)+ε)/normalizer t ≤
      b * shiftSlope187 t pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) -
        (Δ/(G:ℝ)^2 - η)/2 := by
  intro t b z u ht he hε hη
  have hn : 0 < q.p.A := t.many
  have mean : (𝔼 a, q.width l a) = fee t pr l := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,q.total l,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    rfl
  have price : (∑ i, u i)/normalizer t =
      b*((Fintype.card U₀:ℝ)*((𝔼 a, q.width l a)+z) -
       (Fintype.card (Current d):ℝ) * (Module.finrank ℚ E:ℝ) * reserveDepth d p₀ G) -
      ∑ j, savings j :=
    account1699 d p₀ G hn (q.width l) b z savings _ q.p.out.mass_pos
  rw [add_div,add_div,price,mean,ht]
  unfold shiftSlope187
  linarith only [he,hε,hη]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paid1716
