import ChainApply

/-! Replace the ideal matrix premise by a sufficient requirement on
normalized matrices at the first positive cut. The full construction
and the global comparison are still hypotheses. -/
namespace Global366.SlotEnergy.Component
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K} {n : ℕ}

def ChainBounds (x y : K) (C B T A H : ℝ) (m j M k n : ℕ) (η : ℝ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (D : Inputs x y P S L n) (F : ℕ → D.Plans) (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ),
    (∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j))) ∧
    Chain.Covers D X ∧
    (∀ τ, Inputs.idealHS2 X τ < (H * (n:ℝ)^m)^2) ∧
    (∑ t, R (counts D.marked t)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2 ∧
    dispersion D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (T/n + η/4) * cubic K n ∧
    residue D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (B*j*k*(1+1/(n:ℝ))*(1/(n:ℝ)+1/(k:ℝ))^2 + η) * cubic K n ∧
    archError D.build.data (target K n) ≤
      (C*((j:ℝ)/M*(1+1/(n:ℝ))+(1/(n:ℝ)+1/(2*(j:ℝ)))^2) + η) * cubic K n




theorem chain_to_ideal {C B T A H η : ℝ} {m j M k : ℕ}
    (h : ChainBounds x y C B T A H m j M k n η) :
    IdealBounds x y C B T A H m j M k n η := by
  obtain ⟨P,S,L,p,s,l,D,F,X,hX,hc,rest⟩ := h
  apply (any_comp_iff x y C B T A H m j M k n η).mp
  exact ⟨P,S,L,p,s,l,D,F,X,hX,Chain.covers_ideal hc,rest⟩

def ChainEstimates (A : ℤ) : Prop :=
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
      ChainBounds (1-u) (Z-Z^2*u) C B T A₀ H m j M k n η

theorem estimates_from_chains {A : ℤ} (h : ChainEstimates A) : IdealEstimates A := by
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

  refine ⟨A₀,H,m,ha,hh,n₀,?_⟩
  intro n hn' hp' hev
  exact chain_to_ideal (hrow n hn' hp' hev)

theorem from_chains (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → ChainEstimates (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_ideal hc (fun a lo hi => estimates_from_chains (hp a lo hi)) scan


end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.chain_to_ideal
#print axioms Global366.SlotEnergy.Component.estimates_from_chains
#check Global366.SlotEnergy.Component.from_chains
#print axioms Global366.SlotEnergy.Component.from_chains
