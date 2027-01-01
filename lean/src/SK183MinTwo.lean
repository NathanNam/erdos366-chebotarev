import SK183MinSum
import OAI.NumberTheory.Beal.NeutralSubstitution.Minkowski

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open Real NumberField Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis finrank)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} {E : Place K → ℝ}

/-- At any deficient rank-two radius the exceptional row can be
chosen shortest and every row in the failed ball is on its line. -/
theorem twoMinima183 (hg : Good g) (hE : Rounds g E) (hd : finrank K V = 2)
    {R T : ℝ} (htr : T ≤ R)
    (hc : cost g + 2 * overhead183 2 E ≤ R + T) :
    (∃ B : Basis (Fin 2) K V, ∀ i, B i ∈ ball g R) ∨
    (∃ x : V, x ≠ 0 ∧ x ∈ ball g T ∧ radius183 g x = minima183 g 0 ∧
       radius183 g x < T ∧ ∀ y ∈ ball g R, ∃ c : K, c • x = y) := by
  by_cases ha : ∃ B : Basis (Fin 2) K V, ∀ i, B i ∈ ball g R
  · exact Or.inl ha
  right
  obtain ⟨B,hB,he⟩ := (discrete183 hg hE).exists_basis hd
  have h₁ : R < minima183 g 1 := by
    by_contra! hh
    apply ha
    refine ⟨B,fun i => (ballIff183 hg (B.ne_zero i)).mpr ⟨hB i,?_⟩⟩
    rw [he i]
    exact ((discrete183 hg hE).minimum_mono
      (show i.val ≤ 1 from Nat.le_of_lt_succ i.isLt) (by rw [hd]; decide)).trans hh
  have hs := (sumMinima183 hg hE).2
  rw [hd] at hs
  norm_num [Finset.sum_range_succ] at hs
  have ht : radius183 g (B 0) < T := by
    have he₀ : radius183 g (B 0) = minima183 g 0 := he 0
    linarith only [hs,h₁,he₀,hc]
  have hx := (ballIff183 hg (B.ne_zero 0)).mpr ⟨hB 0, ht.le⟩
  refine ⟨B 0,B.ne_zero _,hx,he 0,ht,?_⟩
  intro y hy
  by_contra! hbad
  have li : LinearIndependent K ![B 0,y] := (LinearIndependent.pair_iff' (B.ne_zero 0)).mpr hbad
  have : Nontrivial V := ⟨B 0,0,B.ne_zero _⟩
  apply ha
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [hd]),fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i
  · exact ball_mono htr hx
  · exact hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.twoMinima183
