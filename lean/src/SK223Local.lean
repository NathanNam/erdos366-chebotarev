import SK223Cross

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open OAI.NumberTheory.Transcendence.Arith.Gauge

omit [IsGalois ℚ E] in
theorem std223 (v : FinPlace E) (z : Row E) (hne : z ≠ 0)
    (hz : Box.std.Contains v z) : Real.log (Gauge.sup v.place z) ≤ 0 := by
  rw [Real.log_le_iff_le_exp (good_sup.pos _ hne),Real.exp_zero]
  exact ciSup_le (Box.integral_std v hz)

omit [IsGalois ℚ E] in
/-- The row norm respects the larger allowance. Off the leading
direction the cross form satisfies the smaller one, including when
the latter is negative. -/
theorem local223 (v : FinPlace E) (Q : Quad E) (a b : ℝ) (hab : b ≤ a)
    (hd : Q.det = 1) (hint : v.abv Q.a ≤ 1 ∧ v.abv Q.b ≤ 1 ∧
      v.abv Q.c ≤ 1 ∧ v.abv Q.d ≤ 1)
    (z : Row E) (hne : z ≠ 0) (hz : (quadBox221 Q a b).Contains v z) :
    Real.log (Gauge.sup v.place z) ≤ a ∧
      (cross223 Q.a Q.b z ≠ 0 → Real.log (v.abv (cross223 Q.a Q.b z)) ≤ b) := by
  obtain ⟨c,hc,he⟩ := hz
  constructor
  · apply (Real.log_le_iff_le_exp (good_sup.pos _ hne)).mpr
    have hbound (i j : Fin 2) : v.abv (c i * (quadBox221 Q a b).b i j) ≤ Real.exp a := by
      have hQ : v.abv ((quadBox221 Q a b).b i j) ≤ 1 := by
        fin_cases i <;> fin_cases j
        · exact hint.1
        · exact hint.2.1
        · exact hint.2.2.1
        · exact hint.2.2.2
      rw [map_mul]
      refine (mul_le_of_le_one_right (v.abv.nonneg _) hQ).trans ((hc i).trans ?_)
      apply Real.exp_le_exp.mpr
      fin_cases i
      · exact le_rfl
      · exact hab
    refine ciSup_le fun j => ?_
    rw [he,Fin.sum_univ_two,Pi.add_apply]
    exact (v.isNonarchimedean _ _).trans (max_le (hbound 0 j) (hbound 1 j))
  intro h
  apply (Real.log_le_iff_le_exp (v.abv.pos h)).mpr
  rw [he,crossCoeff223 Q a b hd]
  simpa using (show v.abv (c 1) ≤ Real.exp b from hc 1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.std223
#print axioms Erdos366.Skeleton.Neutral.local223
