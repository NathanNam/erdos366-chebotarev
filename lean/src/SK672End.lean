import SK669End
import SK251Scale
import D57Transfer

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

open Erdos366.Hermite

theorem undo672 (v y : ℂ) (c : ℝ) :
    ‖(Real.exp (-c) : ℂ) * y - v‖ =
      Real.exp (-c) * ‖y - (Real.exp c : ℂ) * v‖ := by
  have h : (Real.exp (-c) : ℂ) * (Real.exp c : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  have he : (Real.exp (-c) : ℂ) * y - v =
      (Real.exp (-c) : ℂ) * (y - (Real.exp c : ℂ) * v) := by
    rw [mul_sub,← mul_assoc,h,one_mul]
  rw [he,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]

omit [Fintype D] [DecidableEq D] in
theorem undoPair672 (Z : Matrix D D ℂ) (i j : D) :
    two251 C Z i j = (Real.exp (-(C i + C j)) : ℂ) * Z i j := by
  rw [show -(C i + C j) = -C i + -C j by ring, Real.exp_add, Complex.ofReal_mul]
  simp only [two251,Matrix.of_apply]
  ring

theorem transfer672 (ha : Aligned ρ T bs) {A d : ℝ} (h : 0 ≤ A) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ disk ρ, ∀ a u, Inputs A a u bs.length →
      ∀ (y : D → ℂ) (Z : Matrix D D ℂ), Z.IsSymm →
      let t := state ρ T bs e μ z a u
      (∀ i, ‖y i - (Real.exp (C i) : ℂ) * t.W i‖ < ε) →
      (∀ i j, ‖Z i j - (Real.exp (C i+C j) : ℂ) * t.X i j‖ < ε) →
      ‖two251 C Z‖ < 1 ∧
        |Q (two251 C Z) (one251 C y) / 2 - Q t.X t.W / 2| < d := by
  obtain ⟨δ,hδ,ht⟩ := Erdos366.Score.transfer ρ T bs e μ 0 ha h hd
  obtain ⟨Y,hY⟩ := column_upper (fun i => Real.exp (-C i))
  obtain ⟨W,hW⟩ := column_upper (fun p : D × D => Real.exp (-(C p.1+C p.2)))
  let M := max 1 (max Y W)
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨δ/M,div_pos hδ hm,?_⟩
  intro z hz a u hi y Z hs t hy hZ
  have small {c : ℝ} {v w : ℂ} (hc : Real.exp (-c) ≤ M)
      (he : ‖w - (Real.exp c : ℂ) * v‖ < δ/M) : ‖(Real.exp (-c) : ℂ) * w - v‖ < δ := by
    rw [undo672]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt
      ((mul_comm _ _).trans_lt ((lt_div_iff₀ hm).mp he))
  have hN : Erdos366.Head.Near ρ T bs e μ 0 δ z a u (one251 C y) (two251 C Z) := by
    simp only [Erdos366.Head.Near,mul_zero,Real.exp_zero,Complex.ofReal_one,one_smul]
    constructor
    · exact fun i => small (le_max_of_le_right (le_max_of_le_left (hY i))) (hy i)
    · intro i j
      rw [undoPair672]
      exact small (le_max_of_le_right (le_max_of_le_right (hW (i,j)))) (hZ i j)
  simpa only [secondScale,firstScale,neg_zero,mul_zero,Real.exp_zero,Complex.ofReal_one,
    one_smul] using ht z hz a u hi _ _ (symm251 C Z hs) hN

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.undo672
#print axioms Erdos366.Skeleton.Neutral.undoPair672
#print axioms Erdos366.Skeleton.Neutral.transfer672
