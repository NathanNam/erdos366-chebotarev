import SK592End
import SK286End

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


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
variable (p : Plan d G) (l : L)
    (s : Gal(E/ℚ) → Prop) (β : Fin 2 → Band)


omit [IsGalois ℚ E] in
theorem point593 (a : Fin p.A) (i : ↥d.positiveMass) (b : Fin (batch G)) (φ : E →+* ℂ) :
    (𝔼 x, (‖φ (sample592 d p l (a,i,b) x)‖^2+1)) =
      (𝔼 r, (‖φ (sample244 d p a i l b r)‖^2+1)) :=
  expect_pi_eval (X:=fun u : Fin p.A × Current d => (p.pkt u.1 (onX d u.2)).Ω)
    (a,.inl (.inl i)) (fun r => ‖φ (sample244 d p a i l b r)‖^2+1)

omit [IsGalois ℚ E] in
theorem mean593 (a : Fin p.A) (i : ↥d.positiveMass) :
    (∑ b : Fin (batch G), 𝔼 φ : E →+* ℂ, 𝔼 x, (‖φ (sample592 d p l (a,i,b) x)‖^2+1)) =
      (batch G:ℝ) * (squareMean d p a (.inl i) l + 1) := by
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp (batch_pos G))
  have he : (𝔼 b : Fin (batch G), 𝔼 φ : E →+* ℂ, 𝔼 x,
      (‖φ (sample592 d p l (a,i,b) x)‖^2+1)) = squareMean d p a (.inl i) l + 1 := by
    simp only [point593 d p l a i]
    simp only [expect_add_distrib,Fintype.expect_const]
    rw [expect_comm]
    exact congrArg (· + 1) (pool244 d p a i l 1)
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin] at he
  exact ((div_eq_iff (batch_pos G).ne').mp he).trans (mul_comm _ _)

omit [IsGalois ℚ E] in
theorem pooled593 (r : ↥d.positiveMass → L) (Y : ℝ)
    (hcap : (∑ a : Fin p.A, ∑ i, (p.tag (r i)).mass *
        (squareMean d p a (.inl i) (r i) + 1)) ≤
        (∑ _ : Fin p.A, ∑ i, (p.tag (r i)).mass) * Y^2) :
    (∑ j : blocks592 d p, (p.tag (r j.2.1)).mass *
      (𝔼 φ : E →+* ℂ, 𝔼 x, (‖φ (sample592 d p (r j.2.1) j x)‖^2+1))) ≤
      (∑ j : blocks592 d p, (p.tag (r j.2.1)).mass)*Y^2 := by
  have h' (a : Fin p.A) (i) :
      (∑ b : Fin (batch G), (p.tag (r i)).mass *
        (𝔼 φ : E →+* ℂ, 𝔼 x, (‖φ (sample592 d p (r i) (a,i,b) x)‖^2+1))) =
        (batch G : ℝ) * ((p.tag (r i)).mass * (squareMean d p a (.inl i) (r i) + 1)) := by
    rw [← Finset.mul_sum,mean593,mul_left_comm]
  have hm (i) : (∑ _ : Fin (batch G), (p.tag (r i)).mass) =
      (batch G : ℝ) * (p.tag (r i)).mass := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [blocks592,Fintype.sum_prod_type,h',hm,← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcap (batch_pos G).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.point593
#print axioms Erdos366.Skeleton.Neutral.mean593
#print axioms Erdos366.Skeleton.Neutral.pooled593
