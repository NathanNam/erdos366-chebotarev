import SK183BandFacts

namespace Erdos366.Skeleton.ShortRows
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Global366 Global366.SlotEnergy Global366.GainLink Global366.GainLink.Packet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

variable (D : Mesh)

/-- Every fixed exceptional set of rational primes is eventually avoided. -/
theorem bandAvoid183 (F : Finset Nat.Primes) {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ p ∈ F, ¬ ∃ m, resonant D (ρ^j) ρ p m := by
  refine (eventually_all_finset F).mpr fun p _ => ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_gt_atTop ((p.val:ℝ) * D.z D.N))] with j hj
  rintro ⟨m,hm⟩
  have h := (div_le_iff₀ (bandPos183 D le_rfl)).mp (resonantOuter183 D hm).1
  exact hj.not_ge ((le_mul_of_one_le_left
    (pow_pos (zero_lt_one.trans hρ) j).le hρ.le).trans h)

variable {E : Type} [Field E] [NumberField E] {x y : E} {T : Family E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}

/-- The two nonstandard local conditions cannot overlap eventually.
Uniform across blocks, places and automorphisms. -/
theorem bandWeight183 (hT : Wdata x y T) {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ p : Nat.Primes, (∃ m, resonant D (ρ^j) ρ p m) →
      ∀ v : PPlace E p.val, (T p v).w = 0 := by
  obtain ⟨F,hF⟩ := hT.2
  filter_upwards [bandAvoid183 D F hρ] with j hj
  exact fun p hp => hF p fun h => hj p h hp

/-- At fixed scale, away from a single finite set the actual local
conditions reduce exactly to coordinatewise integrality. -/
theorem standardRows183 (d : Presentation x y P S L n)
    (hT : Wdata x y T) (s ρ : ℝ) :
    ∃ F : Finset Nat.Primes, ∀ p ∉ F, ∀ v : PPlace E p.val,
      ∀ h : Option S, ∀ σ : Gal(E/ℚ), ∀ χ : Idx n h → E,
        localRows d T D h σ s ρ p v χ ↔ ∀ j, v.val.abv (χ j) ≤ 1 := by
  obtain ⟨A,hA⟩ := hT.2
  refine ⟨A ∪ (finiteResonant183 D s ρ).toFinset,?_⟩
  intro p hp v h σ χ
  have hz : (T p v).w = 0 :=
    hA p (fun ha => hp (Finset.mem_union.mpr (.inl ha))) v
  have hw : ∀ i, weight T n h p v i = 0 := by intro i; simp [weight,hz]
  have hr : ¬ ∃ m, resonant D s ρ p m :=
    fun hm => hp (Finset.mem_union.mpr (.inr (Set.Finite.mem_toFinset _ |>.mpr hm)))
  refine ⟨fun hx => hx.2.2 hw hr, fun hx => ⟨?_,?_,fun _ _ => hx⟩⟩
  · rintro ⟨i,hi⟩
    exact (hi (hw i)).elim
  · exact fun m hm => (hr ⟨m,hm⟩).elim

end
end Erdos366.Skeleton.ShortRows
#print axioms Erdos366.Skeleton.ShortRows.bandAvoid183
#print axioms Erdos366.Skeleton.ShortRows.bandWeight183
#print axioms Erdos366.Skeleton.ShortRows.standardRows183
