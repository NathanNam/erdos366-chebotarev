import A6Block
import A6Quad
import A6Reflect
import A6Trace

noncomputable section
open Matrix
namespace Erdos366.A6
namespace Bands
variable {ι : Type} [LinearOrder ι] [Fintype ι] (s : Bands ι)

def chosenG := s.Gsplit (s.Rᵀ * s.R)
def chosenK := s.Ksplit (s.Rᵀ * s.R)

/-- Keep the actual metric and pivot formulas visible for the later spacing argument. -/
theorem witnesses :
    ∃ L U, s.admissible s.chosenG s.chosenK L U ∧ s.quad s.chosenG s.chosenK ∧
      s.cost L U = s.P0 ∧ s.chosenG.trace ≤ s.cap ∧
      (∀ i, L i i = if s.b i < 0 then Real.sqrt (s.Frev i) else Real.sqrt (s.F i)) ∧
      (∀ i, U i i = (if s.b i < 0 then Real.sqrt (s.F i) else Real.sqrt (s.Frev i))⁻¹) := by
  have hf (i : ι) : 0 < s.Frev i := by
    rw [← s.reflect_F]
    exact s.reflect.F_pos _
  have hR (i : ι) : 0 < s.R i i := by
    rw [s.R_diag]
    exact Real.sqrt_pos.mpr (s.F_pos i)
  have hS (i : ι) : s.S i i = Real.sqrt (s.Frev i) := by
    rw [← s.reflect_F]
    exact s.reflect.R_diag _
  have hSpos (i : ι) : 0 < s.S i i := by
    rw [hS]
    exact Real.sqrt_pos.mpr (hf i)
  have hl (i j : ι) (h : i < j) : s.S i j = 0 :=
    s.reflect.R_zero (i := OrderDual.toDual i) (j := OrderDual.toDual j) h
  obtain ⟨L, U, ha, h₁, h₂⟩ := s.blocks s.R s.S (fun _ _ h => s.R_zero h)
    hl hR hSpos s.reflect_gram
  simp only [hS, s.R_diag] at h₁ h₂
  refine ⟨L, U, ha, s.split_quad _ s.gram_one, s.split_cost L U s.F_pos hf h₁ h₂,
    ?_, h₁, h₂⟩
  have he : s.chosenG.trace = (s.Rᵀ * s.R).trace := by
    simp [chosenG, Gsplit, Matrix.trace]
  rw [he]
  exact s.trace_cap

#print axioms witnesses

end Bands

/-- Spectral.tex, Lemma 5.11, "Pivots for separated bands" (lem:A6). -/
theorem separated_pivots : SeparatedPivots := by
  intro ι _ _ _ s
  obtain ⟨L, U, ha, hq, hp, ht, _⟩ := s.witnesses
  exact ⟨s.chosenG, s.chosenK, L, U, ha, hq, hp, ht⟩

/-- With positive widths, checking only adjacent gaps gives exactly 'Bands.sep'. -/
theorem gaps_iff {k : ℕ} (a b : Fin k → ℝ) (hw : ∀ i, a i < b i) :
    (∀ i j : Fin k, i.val + 1 = j.val → b i < a j) ↔
    (∀ {i j : Fin k}, i < j → b i < a j) := by
  constructor
  · intro h i j hij
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      induction j using Fin.inductionOn with
      | zero => exact False.elim ((Fin.not_lt_zero _) hij)
      | succ j ih =>
        have h' := h j.castSucc j.succ rfl
        rcases lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hij) with e|e
        · exact ((ih e).trans (hw _)).trans h'
        · exact e.symm ▸ h'
  · intro h i j e
    exact h (Fin.lt_def.mpr (by omega))

/-- The same conclusion with a literal list and only adjacent gaps as inputs. -/
theorem listed_pivots {k : ℕ} (hk : 0 < k) (a b : Fin k → ℝ)
    (hw : ∀ i, a i < b i) (hs : ∀ i, b i < 0 ∨ 0 < a i)
    (hg : ∀ i j : Fin k, i.val + 1 = j.val → b i < a j) :
    (Bands.mk a b hw hs ((gaps_iff a b hw).mp hg)).Pivots := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact separated_pivots _

#print axioms separated_pivots
#print axioms gaps_iff
#print axioms listed_pivots

end Erdos366.A6
