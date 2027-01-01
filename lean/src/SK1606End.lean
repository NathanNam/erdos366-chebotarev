import SK1594Retain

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
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1350000
set_option maxRecDepth 13400
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "J₀" => Fin (Fintype.card (Alphabet d ⊕ Y₀))
variable (e : Fin (Count d) ⊕ (Extra (Padded d)) ≃ (Fin (Fintype.card (Alphabet d ⊕ (Extra (Padded d))))))
    (T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E))

def levels1606 (H : ℝ) (h : Fin N → ℝ) : J₀ → ℝ :=
  fun k => Sum.elim (fun i => H-h (Fin.rev i)) (fun _ => 0) (e.symm k)

theorem ordered1606
    (h₁ : ∀ i j, e (.inl i) < e (.inl j) ↔ i < j)
    (h₂ : ∀ i j, e (.inl i) < e (.inr j))
    {H cap : ℝ} (hH : 0 ≤ H) (hcap : H ≤ cap)
    (h : Fin N → ℝ) (ha : Antitone h) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    Antitone (levels1606 d e H h) ∧
    (∀ j, 0 ≤ levels1606 d e H h j ∧ levels1606 d e H h j ≤ cap) ∧
    (∀ j, levels1606 d e H h (e (.inl (Fin.rev j))) = H-h j) ∧
    (∀ j, levels1606 d e H h (e (.inr j)) = 0) := by
  have left (i : Fin N) : levels1606 d e H h (e (.inl i)) = H-h (Fin.rev i) := by
    simp [levels1606]
  have right (i : Y₀) : levels1606 d e H h (e (.inr i)) = 0 := by simp [levels1606]
  refine ⟨?_,?_,fun j => by rw [left,Fin.rev_rev],right⟩
  · intro i j hij
    obtain hlt|heq := lt_or_eq_of_le hij
    · obtain ⟨a|a,rfl⟩ := e.surjective i <;> obtain ⟨b|b,rfl⟩ := e.surjective j
      · rw [left,left]
        exact sub_le_sub_left (ha (Fin.rev_lt_rev.mpr ((h₁ a b).mp hlt)).le) _
      · rw [right,left]
        exact sub_nonneg.mpr (hh _).2
      · exact ((h₂ b a).not_gt hlt).elim
      · rw [right,right]
    · rw [heq]
  · intro i
    obtain ⟨a|a,rfl⟩ := e.surjective i
    · rw [left]
      exact ⟨sub_nonneg.mpr (hh _).2,(sub_le_self H (hh _).1).trans hcap⟩
    · rw [right]
      exact ⟨le_rfl,hH.trans hcap⟩

theorem test1606 {B : ℝ} (hG : B ≤ (G:ℝ))
    (hm : Function.Bijective T.mulVec)
    (hb : ∀ i c (σ : E →ₐ[ℚ] ℂ), Real.log (max 1 ‖σ (T i c : E)‖) ≤ B * (G:ℝ)^3) :
    Function.Bijective (T.submatrix e.symm id).mulVec ∧
      boundedEntries (T.submatrix e.symm id) (Real.exp ((G:ℝ)^4)) := by
  constructor
  · let U := Equiv.arrowCongr e (Equiv.refl (𝓞 E))
    exact U.bijective.comp hm
  · intro i c σ
    have bh : B * (G:ℝ)^3 ≤ (G:ℝ)^4 := by
      rw [show (G:ℝ)^4 = G * (G:ℝ)^3 by ring]
      exact mul_le_mul_of_nonneg_right hG (by positivity)
    refine (le_max_right 1 ‖σ (T (e.symm i) c : E)‖).trans ?_
    exact (Real.log_le_iff_le_exp (by positivity)).mp ((hb _ _ σ).trans bh)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.levels1606
#print axioms Erdos366.Skeleton.Neutral.ordered1606
#print axioms Erdos366.Skeleton.Neutral.test1606
