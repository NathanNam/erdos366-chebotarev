import SK1605General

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

theorem reverseLength1605
    (h₁ : ∀ i j, e (.inl i) < e (.inl j) ↔ i < j)
    (h₂ : ∀ i j, e (.inl i) < e (.inr j))
    (A : Matrix (Fin N) (Alphabet d ⊕ Y₀) (𝓞 E))
    (ha : ∀ i, T (.inl (Fin.rev i)) = A i)
    (s : Alphabet d ⊕ Y₀ → ℝ) (i : Fin N) :
    gamma (T.submatrix e.symm id) s (· < ·) (e (.inl (Fin.rev i))) =
      gamma A s (fun j k => k < j) i := by
  refine restrictGamma1605 (T.submatrix e.symm id) A
    (fun j => e (.inl (Fin.rev j))) (· < ·) (fun j k => k < j) s ?_ ?_ i
  · intro j
    funext c
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq, ha]
  · intro a j
    constructor
    · intro hj
      obtain ⟨k|k,rfl⟩ := e.surjective j
      · exact ⟨Fin.rev k, Fin.lt_rev_iff.mp ((h₁ _ _).mp hj), by rw [Fin.rev_rev]⟩
      · exact ((h₂ _ _).not_gt hj).elim
    · rintro ⟨k,hk,rfl⟩
      exact (h₁ _ _).mpr (Fin.rev_lt_rev.mpr hk)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reverseLength1605
