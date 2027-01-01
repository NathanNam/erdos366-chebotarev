import VariancePlateau
import VariancePair
import VarianceSum
import VarianceCells

/-! A cubic lower bound on the unweighted R2 gap for the unlocalized
profiles. Other signed terms in dispersion are left entirely open. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
variable [IsGalois ℚ K] {L : Type} [Fintype L]

def squareGap {P S : Type} [Fintype P] [Fintype S] (D : Inputs x y P S L n) (i : P) :=
  (∑ l, R2 (indicator D.marked i l) / ((2:ℝ)^D.depth l)⁻¹) - R2 (counts D.marked i)

theorem row_floor (x y c d : K) (n J : ℕ) (d₀ : Listing (Aut K)) :
    let A := construct x y c d n J d₀
    ∀ (D : Inputs x y (Coord n A.S) A.S L n), D.mesh = grid → counts D.marked = A.raw →
    ∀ i, (Module.finrank ℚ K:ℝ)* (19/750*(n:ℝ)^2) ≤ squareGap D i := by
  intro A D hm hq i
  unfold squareGap
  rw [variance_sum,hm]
  have ha (g : Aut K) : 19/750 * (n:ℝ)^2 ≤ ∑ m ∈ range grid.N,
      variance D i g (grid.z m) * (1/grid.z m - 1/grid.z (m+1)) := by
    rw [show 19/750*(n:ℝ)^2 = 19/25*(n:ℝ)^2 /30 by ring]
    apply cells_floor _ _ (variance_nonneg D i g)
    intro a ha b hb
    apply variance_pair D i g
    · have he := trace_flat x y c d n J d₀ g (u:=a) (by linarith [ha.1]) i
      rw [hq, he, cut_late ha, mul_one]
    · have he := trace_flat x y c d n J d₀ g (u:=b) hb.1 i
      rw [hq, he, cut_early hb, mul_comm]
  have h := sum_le_sum (s:=univ) (fun g _ => ha g)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card (α:=Aut K),
    IsGalois.card_aut_eq_finrank] at h
  exact h

theorem total_floor (x y c d : K) (n J : ℕ) (d₀ : Listing (Aut K)) :
    let A := construct x y c d n J d₀
    ∀ (D : Inputs x y (Coord n A.S) A.S L n), D.mesh = grid → counts D.marked = A.raw →
    19/750 * cubic K n ≤ ∑ i, squareGap D i := by
  intro A D hm hq
  have h := sum_le_sum (s:=univ) (fun i _ => row_floor x y c d n J d₀ D hm hq i)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  refine le_trans ?_ h
  have hcard : (n:ℝ) ≤ Fintype.card (Coord n A.S) := by
    change _ ≤ (Fintype.card (Fin (n+1) ⊕ A.S):ℝ)
    rw [Fintype.card_sum,Fintype.card_fin]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card A.S)]
  unfold cubic
  calc
    _ = (n:ℝ) * (Module.finrank ℚ K * (19/750*(n:ℝ)^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms row_floor
#print axioms total_floor
