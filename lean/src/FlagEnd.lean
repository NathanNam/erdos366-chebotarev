import FlagPrices

/-! The Section 9 estimates can now be stated on input data. Each cost
uses the very same marks, shares, scalar orders and packet matrix.
The construction of those data and these bounds remain open. -/
namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K} {n : ℕ}

def Inputs.HS2 (D : Inputs x y P S L n) (τ : K →ₐ[ℚ] ℂ) : ℝ :=
  ∑ j, ∑ i, ‖euclideanRow (D.flag.old j) τ i‖^2 / coordWeight i

/-- Each energy term below reads only the marks, shares, mesh and scalar
profiles. The integrated determinant is evaluated from the input minors. -/
def InputBounds (x y : K) (C B T A H : ℝ) (m j M k n : ℕ) (η : ℝ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (D : Inputs x y P S L n),
    (∀ τ, D.HS2 τ ≤ (H * (n:ℝ)^m)^2) ∧
    (∑ t, R (counts D.marked t)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2 ∧
    dispersion D.build.data (Module.finrank ℚ K) (fieldDisc K) + D.defect ≤
      (T/n + η/2) * cubic K n ∧
    residue D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (B*j*k*(1+1/(n:ℝ))*(1/(n:ℝ)+1/(k:ℝ))^2 + η) * cubic K n ∧
    archError D.build.data (target K n) ≤
      (C*((j:ℝ)/M*(1+1/(n:ℝ))+(1/(n:ℝ)+1/(2*(j:ℝ)))^2) + η) * cubic K n

theorem input_rows {C B T A H η : ℝ} {m j M k : ℕ}
    (ha : 0 ≤ A) (hh : 1 ≤ H) (he : 0 < η) (hn : 1 ≤ (n:ℝ))
    (hg : growthCut A H m (η/2) ≤ (n:ℝ))
    (h : InputBounds x y C B T A H m j M k n η) :
    RowBounds x y C B T j M k n η := by
  obtain ⟨P,S,L,p,s,l,D,h₀,hr,h₁,h₂,h₃⟩ := h
  rw [← D.defect_eq] at h₁
  exact rowBounds_of_growth D.build ha hh he hn hg h₀ hr D.regular h₁ h₂ h₃

def InputEstimates (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ T : ℝ, 0 ≤ T ∧ ∀ η : ℝ, 0 < η →
    ∃ A₀ H : ℝ, ∃ m : ℕ, 0 ≤ A₀ ∧ 1 ≤ H ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n →
      InputBounds (1-u) (Z-Z^2*u) C B T A₀ H m j M k n η

theorem estimates_of_inputs {A : ℤ} (h : InputEstimates A) : Estimates A := by
  intro R hR ζ hz hn i
  obtain ⟨C,hc,hj⟩ := h R hR ζ hz hn i
  refine ⟨C,hc,fun j hj' => ?_⟩
  obtain ⟨b,hb⟩ := hj j hj'
  refine ⟨b,?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨B,hB,hk⟩ := hb M hm hp F e Z u hf hZ hu
  refine ⟨B,hB,fun k hk' => ?_⟩
  obtain ⟨T,hT,hη⟩ := hk k hk'
  refine ⟨T,hT,fun η he => ?_⟩
  obtain ⟨A₀,H,m,ha,hh,n₀,hrow⟩ := hη η he
  obtain ⟨n₁,hg⟩ := growth_threshold A₀ H m (η/2)
  refine ⟨max n₀ n₁,?_⟩
  intro n hn' hp' hev
  obtain ⟨h1,h2⟩ := hg n ((le_max_right _ _).trans hn')
  exact input_rows ha hh he h1 h2 (hrow n ((le_max_left _ _).trans hn') hp' hev)

theorem from_inputs (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → InputEstimates (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_estimates hc (fun a lo hi => estimates_of_inputs (hp a lo hi)) scan

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.input_rows
#print axioms Global366.SlotEnergy.Component.estimates_of_inputs
#check Global366.SlotEnergy.Component.from_inputs
#print axioms Global366.SlotEnergy.Component.from_inputs
