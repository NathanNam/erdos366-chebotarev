import SK174End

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.Skeleton.ShortRows

omit [IsGalois ℚ E] [Fintype S] in
/-- Integer flags are fixed pointwise, including at weighted places.
The place itself is held fixed throughout. -/
theorem auxFlagFixed (T : Family E) (σ : Gal(E/ℚ)) (h : Option S)
    (p : Nat.Primes) (v : PPlace E p.val) (i j : Idx n h) :
    σ (flagAt T n h p v i j) = flagAt T n h p v i j := by
  unfold flagAt
  dsimp only
  split
  · simp only [SymStep.entry, map_sum, apply_ite σ, map_zero, map_mul, map_pow,
      map_natCast, map_intCast]
  · exact map_one σ

omit [IsGalois ℚ E] in
private theorem inverseLabel (φ σ : Gal(E/ℚ)) (z : E) :
    σ ((φ⁻¹ * σ).symm z) = φ z := by
  change (σ * (φ⁻¹ * σ)⁻¹) z = φ z
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

omit [IsGalois ℚ E] in
/-- On a positive-order symmetric restriction the conjugated entry
depends on the Frobenius label alone. No condition on order-zero rows. -/
theorem auxLeadingFixed (φ σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u)
    (i j : Idx n (none : Option S))
    (hi : 0 < orders d none (φ⁻¹ * σ) u i) :
    σ (d.rows.finalRows (φ⁻¹ * σ) u (column n none i) (column n none j)) =
      SymStep.entry n i.val j.val (φ x) (φ y) (φ d.form.c) (φ d.form.d) := by
  change σ (d.rows.finalRows (φ⁻¹ * σ) u (.inl i) (.inl j)) = _
  rw [d.form.leading _ u hu i hi j]
  simp only [SymStep.entry, map_sum, apply_ite σ, map_zero, map_mul, map_pow,
    map_natCast, inverseLabel]

omit [IsGalois ℚ E] in
private theorem sameSymRows (T : Family E) (D : Mesh) (σ τ : Gal(E/ℚ))
    (s ρ : ℝ) (p : Nat.Primes) (v : PPlace E p.val)
    (χ : Idx n (none : Option S) → E)
    (hr : localRows d T D none σ s ρ p v χ) :
    localRows d T D none τ s ρ p v χ := by
  dsimp only [localRows] at hr ⊢
  refine ⟨?_, ?_, hr.2.2⟩
  · simpa only [auxFlagFixed] using hr.1
  · intro m hm
    obtain ⟨z,hz,hj⟩ := hr.2.1 m hm
    refine ⟨z,hz,?_⟩
    let u := (D.z m + D.z (m+1))/2
    have h₀ : 0 < D.z m :=
      D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hm.1.le (Nat.zero_le _))
    have h₁ : 0 < D.z (m+1) :=
      D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hm.1 (Nat.zero_le _))
    have hu : 0 < u := by unfold u; positivity
    have eq : orders d none ((frob v.val)⁻¹ * τ) u =
        orders d none ((frob v.val)⁻¹ * σ) u := rfl
    intro j
    rw [eq]
    refine le_trans (le_of_eq ?_) (hj j)
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    next hn =>
      have hi := Nat.pos_of_ne_zero hn
      rw [auxLeadingFixed d (frob v.val) τ hu i j hi,
        auxLeadingFixed d (frob v.val) σ hu i j hi]

omit [IsGalois ℚ E] in
/-- The symmetric local condition is the same for all conjugate labels,
both with nonzero weights and at resonances. -/
theorem symLocalRowsIff (T : Family E) (D : Mesh) (σ τ : Gal(E/ℚ))
    (s ρ : ℝ) (p : Nat.Primes) (v : PPlace E p.val)
    (χ : Idx n (none : Option S) → E) :
    localRows d T D none σ s ρ p v χ ↔ localRows d T D none τ s ρ p v χ :=
  ⟨sameSymRows d T D σ τ s ρ p v χ, sameSymRows d T D τ σ s ρ p v χ⟩

omit [IsGalois ℚ E] in
/-- At a fixed frequency the same symmetric basis works for every label.
There is no intersection of separate sets of good indices. -/
theorem symAtBandIff (T : Family E) (D : Mesh) (σ τ : Gal(E/ℚ))
    (η ρ : ℝ) (j : ℕ) :
    atBand d T D none σ η ρ j ↔ atBand d T D none τ η ρ j := by
  simp only [atBand, symLocalRowsIff d T D σ τ]

omit [IsGalois ℚ E] in
/-- Put the basis outside the universal quantifier over labels.
The size bound and the index are unchanged. -/
theorem symSharedBasis (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))
    (η ρ : ℝ) (j : ℕ) (h : atBand d T D none σ η ρ j) :
    ∃ χ : Module.Basis (Idx n (none : Option S)) E (Idx n (none : Option S) → E),
      ∀ i, (∀ τ : Gal(E/ℚ), ∀ p : Nat.Primes, ∀ v : PPlace E p.val,
        localRows d T D none τ (ρ^j) ρ p v (χ i)) ∧
        ∀ (ι : E →ₐ[ℚ] ℂ) l, ‖ι (χ i l)‖ ≤ Real.exp (ρ^j * (-delta d none + η)) := by
  obtain ⟨χ,hχ⟩ := h
  exact ⟨χ, fun i => ⟨fun τ p v =>
    (symLocalRowsIff d T D σ τ _ _ p v (χ i)).mp ((hχ i).1 p v), (hχ i).2⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.auxFlagFixed
#print axioms Erdos366.Skeleton.Neutral.auxLeadingFixed
#print axioms Erdos366.Skeleton.Neutral.symLocalRowsIff
#print axioms Erdos366.Skeleton.Neutral.symAtBandIff
#print axioms Erdos366.Skeleton.Neutral.symSharedBasis
