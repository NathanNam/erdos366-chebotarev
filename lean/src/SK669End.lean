import SK661End
import B57Limit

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

def rows669 (L : Matrix D D ℂ) : Matrix D D ℂ :=
  Matrix.of fun i j => normalized ρ e (C i) L i j

def first669 (z : I → ℂ) (i : D) : ℂ := offset ρ T bs e μ (C i) z i

def second669 (z : I → ℂ) : Matrix D D ℂ :=
  Matrix.of fun i j => tensor ρ T bs e μ ((C i + C j)/2) z i j

theorem scale669 (ha : Aligned ρ T bs) {z : I → ℂ} (hz : z ∈ disk ρ)
    (a : ℕ → D → ℂ) (u : D → ℂ) :
    (fun i => (Real.exp (C i) : ℂ) * (state ρ T bs e μ z a u).W i) =
      diagonal (z ∘ e) *ᵥ (ideal ρ T z a u bs +
        rows669 ρ e C (inlet T bs) *ᵥ ideal ρ T z a u bs) + first669 ρ T bs e μ C z := by
  funext i
  have h := congrFun (scaled ρ T bs e μ (C i) ha hz a u) i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mulVec_diagonal] at h ⊢
  exact h

theorem scalePair669 (z : I → ℂ) (a : ℕ → D → ℂ) (u : D → ℂ) (i j : D) :
    (Real.exp (C i + C j) : ℂ) * (state ρ T bs e μ z a u).X i j =
      second669 ρ T bs e μ C z i j := by
  have h := congrArg (fun A : Matrix D D ℂ => A i j)
    (restore_X ρ T bs e μ ((C i+C j)/2) z a u)
  rw [show 2*((C i+C j)/2) = C i+C j by ring] at h
  exact h

omit [Fintype I] in
theorem lower669 (L : Matrix D D ℂ) (l : D → ℝ) (hi : Function.Injective l)
    (ho : ∀ i j, L i j ≠ 0 → l j ≤ l i)
    (hs : ∀ i, (Real.exp (ρ (e i)) : ℂ) = (Real.exp (C i) : ℂ) * L i i) :
    Erdos366.Head.ordered l (rows669 ρ e C L) := by
  intro i j h
  change normalized ρ e (C i) L i j ≠ 0 at h
  rw [normalized,Matrix.sub_apply,diagonal_mul,Matrix.one_apply] at h
  by_cases he : i = j
  · subst j
    have hx : (Real.exp (C i) : ℂ) * Erdos366.Edge.scale ρ e i * L i i = 1 := by
      rw [Erdos366.Edge.scale,mul_right_comm,← hs,mul_inv_cancel₀]
      exact_mod_cast (Real.exp_pos _).ne'
    exact (h (by rw [hx,ite_eq_left rfl,sub_self])).elim
  have hl : L i j ≠ 0 := fun h0 => h (by simp [he,h0])
  exact lt_of_le_of_ne (ho i j hl) (fun eq => he (hi eq.symm))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rows669
#print axioms Erdos366.Skeleton.Neutral.first669
#print axioms Erdos366.Skeleton.Neutral.second669
#print axioms Erdos366.Skeleton.Neutral.scale669
#print axioms Erdos366.Skeleton.Neutral.scalePair669
#print axioms Erdos366.Skeleton.Neutral.lower669
