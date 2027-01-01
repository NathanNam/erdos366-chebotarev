import CutoffFamily

/-! Place the degree before the profile truncation and the algebraic
approximation, keeping the growth constants independent of the degree.
This is a sufficient packet hypothesis, not a construction. -/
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

def CutoffEstimates (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (p q z m : ℕ) (W H : ℝ), 0 ≤ W ∧ 1 ≤ H ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n →
      CutoffFamily (1-u) (Z-Z^2*u) C B W H p q z m j M k n

theorem inputs_of_cutoffs {A : ℤ} (h : CutoffEstimates A) : InputEstimates A := by
  intro R hR ζ hz hn i
  obtain ⟨C,hc,hj⟩ := h R hR ζ hz hn i
  refine ⟨C,hc,fun j hj' => ?_⟩
  obtain ⟨b,hb⟩ := hj j hj'
  refine ⟨b,?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨B,hB,hk⟩ := hb M hm hp F e Z u hf hZ hu
  refine ⟨B,hB,fun k hk' => ?_⟩
  obtain ⟨p,q,z,m,W,H,hW,hH,n₀,hrow⟩ := hk k hk'
  refine ⟨curve p z W,by unfold curve; positivity, fun η he => ?_⟩
  refine ⟨(p:ℝ)*q,H,m,by positivity,hH,n₀,?_⟩
  intro n hn' hp' hev
  exact family_inputs hp' hev hW (hrow n hn' hp' hev) he

theorem from_cutoffs (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → CutoffEstimates (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_inputs hc (fun a lo hi => inputs_of_cutoffs (hp a lo hi)) scan

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms inputs_of_cutoffs
#print axioms from_cutoffs
