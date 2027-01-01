import CarryFamily
import CutoffEnd

/-! Separate the analytic estimates for two carries and a compact indicator
from the geometric assembly. Neither hypothesis asks for a dispersion bound. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K}
  {n r t m j M k : ℕ} {B C T A H η : ℝ}

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Change RealLocal
open OAI.NumberTheory.Transcendence.Arith Read366 Profile366 Fontaine93 Weighted93

def CarryAssembly (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
    ∃ (T : Slots F M) (B : ℝ), 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (p q z m : ℕ) (H : ℝ), 1 ≤ H ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n →
      CarryFamily T (1-u) (Z-Z^2*u) C B H p q z m j k n

def AnalyticAt (A : ℤ) : Prop :=
  ∃ b : ℕ, ∀ M : ℕ, b ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
    Polynomial.IsSplittingField ℚ F (enlarged A M) → ∀ T : Slots F M, NullPairs T

theorem cutoff_of_carries {A : ℤ} (h : CarryAssembly A) (ha : AnalyticAt A) :
    CutoffEstimates A := by
  obtain ⟨a,h₀⟩ := ha
  intro R hR ζ hz hn i
  obtain ⟨C,hc,hj⟩ := h R hR ζ hz hn i
  refine ⟨C,hc,fun j hj' => ?_⟩
  obtain ⟨b,hb⟩ := hj j hj'
  refine ⟨max a b,?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨τ,B,hB,hk⟩ := hb M ((le_max_right _ _).trans hm) hp F e Z u hf hZ hu
  have hτ := h₀ M ((le_max_left _ _).trans hm) hp F hf τ
  obtain ⟨W,hW,hw⟩ := bounded_bits F
  refine ⟨B,hB,fun k hk' => ?_⟩
  obtain ⟨p,q,z,m,H,hH,n₀,hrow⟩ := hk k hk'
  refine ⟨p,q,z,m,W,H,hW,hH,n₀,?_⟩
  intro n hn' hp' hev
  exact family_of_carries hτ hw (hrow n hn' hp' hev)

theorem from_carries (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → AnalyticAt (-(a:ℤ)))
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → CarryAssembly (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_cutoffs hc (fun a l u => cutoff_of_carries (hp a l u) (ha a l u)) scan

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms cutoff_of_carries
#print axioms from_carries
