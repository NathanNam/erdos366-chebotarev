import SK1143End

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


open Erdos366.Noise
set_option maxHeartbeats 2100000
set_option maxRecDepth 40000
variable {Λ F A : Type} {D : Λ → Type} {N : Λ → ℕ} [Field F]
    (P : Finset Nat.Primes) (b : ℕ) (w : P → F)
    (hw : ∀ j : P, IsPrimitiveRoot (w j) (gridSize b j.val - 1))
    (f : ∀ t, A → Fin (N t) → D t → F)

include hw in
theorem torsion1145 : phases209 (word1135 P b w) := by
  intro v
  have h : IsOfFinOrder (word1135 P b w v) := by
    unfold word1135
    refine Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) (by simp) ?_
    intro p _
    have hpos : 0 < gridSize b p.val - 1 := by
      rw [← size1134]
      exact Nat.sub_pos_of_lt (Seed.one_lt_q _ _)
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_,hpos,by rw [pow_right_comm,(hw p).pow_eq_one,one_pow]⟩
  exact h.exists_pow_eq_one

include hw in
theorem integral1145 (hf : ∀ t s j i, IsIntegral ℤ (f t s j i)) :
    ∀ t i j u, IsIntegral ℤ (samples1143 f (word1135 P b w) t i j u) := by
  intro t i j u
  refine IsIntegral.add ?_ (phaseIntegral209 (torsion1145 P b w hw) (u.2 t i j))
  change IsIntegral ℤ (bare1142 (f t) u.1 i j)
  cases j using Fin.lastCases
  · rw [bare1142,Fin.lastCases_last]
    exact isIntegral_zero
  rw [bare1142,Fin.lastCases_castSucc]
  exact hf _ _ _ _

include hw in
theorem bound1145 (τ : F →+* ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ t s j i, ‖τ (f t s j i)‖ ≤ C) :
    ∀ t i j u, ‖τ (samples1143 f (word1135 P b w) t i j u)‖ ≤ C + 1 := by
  intro t i j u
  have ha : ‖τ (bare1142 (f t) u.1 i j)‖ ≤ C := by
    cases j using Fin.lastCases
    · rwa [bare1142,Fin.lastCases_last,map_zero,norm_zero]
    rw [bare1142,Fin.lastCases_castSucc]
    exact hf _ _ _ _
  obtain ⟨k,hk,he⟩ := torsion1145 P b w hw (u.2 t i j)
  rw [samples1143,filled1142,map_add]
  refine (norm_add_le _ _).trans (add_le_add ha (le_of_eq ?_))
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,he,map_one]) hk.ne'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.torsion1145
#print axioms Erdos366.Skeleton.Neutral.integral1145
#print axioms Erdos366.Skeleton.Neutral.bound1145
