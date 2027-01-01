import SK1496GammaA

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


open Finset Global366.GainLink.Packet
open MeasureTheory

omit [IsGalois ℚ E] in
theorem massPos1496 (i : Padded d) : 0 ≤ scaledMass d i := by
  rcases i with i|i
  · unfold scaledMass
    rw [Sum.elim_inl]
    refine div_nonneg (sum_nonneg fun g _ => ?_) (Nat.cast_nonneg _)
    exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
      div_nonneg (Nat.cast_nonneg _) (le_of_lt (Set.mem_Ioi.mp hu))
  · exact le_rfl

omit [IsGalois ℚ E] in
theorem gammaMix1496 (M : Matrix (TestIndex d) (Current d) (𝓞 E)) (D : ℝ) (i : TestIndex d) :
    |gamma (mixedRows d M) (factors (scaledMass d) D) (· < ·) i -
      gamma M (Sum.elim (fun k => Real.exp (scaledMass d k)) (fun _ => 1)) (· < ·) i| ≤
      (Module.finrank ℚ E : ℝ) * Real.log (1 + Real.exp (-D)) := by
  let s : Current d → ℝ := Sum.elim (fun k => Real.exp (scaledMass d k)) (fun _ => 1)
  let t : Alphabet d → ℝ := factors (scaledMass d) D
  let r : Current d → ℝ := fun c => Real.exp (-D) / s c
  let e : Current d ⊕ Current d ≃ Alphabet d := Equiv.sumAssoc _ _ _
  have hp (c : Current d) : 1 ≤ s c := by
    rcases c with c|c
    · exact Real.one_le_exp (massPos1496 d c)
    · exact le_rfl
  have hd (c : Current d) : 0 < s c := zero_lt_one.trans_le (hp c)
  have hu (c : Current d) : |r c| ≤ Real.exp (-D) := by
    have := (hd c)
    unfold r
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le this.le)]
    exact div_le_self (Real.exp_pos _).le (hp c)
  unfold gamma
  refine gammaSum1496 _ _ _ fun σ => ?_
  let a : TestIndex d → EuclideanSpace ℂ (Current d) := fun j =>
    WithLp.toLp 2 (fun c => σ (M j c : E) * (s c : ℂ))
  let b : TestIndex d → EuclideanSpace ℂ (Alphabet d) := fun j =>
    WithLp.toLp 2 (fun c => σ (mixedRows d M j c : E) * (t c : ℂ))
  have downRow (j : TestIndex d) : dropRows242 e (b j) = a j := by
    apply PiLp.ext
    rintro (x|y) <;> rfl
  have upRow (j : TestIndex d) : duplicate1496 e r (a j) = b j := by
    apply PiLp.ext
    intro y
    obtain ⟨c|c,rfl⟩ := e.surjective y
    · rcases c with x|y <;> rfl
    · change ((Real.exp (-D) / s c : ℝ) : ℂ) * (σ (M j c : E) * (s c : ℂ)) =
        σ (M j c : E) * (Real.exp (-D) : ℂ)
      rw [Complex.ofReal_div]
      have hn : (s c : ℂ) ≠ 0 := by exact_mod_cast (hd c).ne'
      field_simp
  let A := {z | ∃ j, j < i ∧ z = a j}
  let B := {z | ∃ j, j < i ∧ z = b j}
  refine logTight1496 ?_ (Real.exp_pos _).le ?_ ?_
  · exact (Metric.le_infDist (x:=a i) (s:=(Submodule.span ℂ A : Set (EuclideanSpace ℂ (Current d)))) ⟨0, (Submodule.span ℂ A).zero_mem⟩).mpr fun _ _ => dist_nonneg
  · refine spanDist242 (A:=B) (B:=A) (dropRows242 e) (projectNorm242 e) (downRow i) ?_
    rintro _ ⟨j,hj,rfl⟩
    exact Submodule.subset_span ⟨j,hj,downRow j⟩
  · refine spanDistance1496 (A:=A) (B:=B) (duplicate1496 e r) (by positivity)
      (duplicateNorm1496 e (Real.exp_pos _).le hu) (upRow i) ?_
    rintro _ ⟨j,hj,rfl⟩
    exact Submodule.subset_span ⟨j,hj,upRow j⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.massPos1496
#print axioms Erdos366.Skeleton.Neutral.gammaMix1496
