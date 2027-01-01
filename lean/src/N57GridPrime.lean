import N57Roots
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Every root occurs exactly once before adjoining the second copy of 1. -/
theorem grid_complete {d : ℕ} (hd : 2 < d) {ζ : ℂ} (hz : IsPrimitiveRoot ζ d)
    (z : ℂ) (h : z ^ d = 1) : ∃! i : Fin d, gridValue d ζ (some i) = z := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one h
  refine ⟨⟨i, hi⟩,he,fun j hj => Fin.ext ?_⟩
  exact hz.pow_inj j.isLt hi (hj.trans he.symm)

theorem grid_power_exists (b : ℕ) (p : Nat.Primes) :
    ∃ a : ℕ, 1 ≤ a ∧ b ^ 2 ≤ p.val ^ a := by
  refine ⟨b ^ 2 + 1, Nat.succ_pos _, ?_⟩
  exact (Nat.le_succ _).trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left p.property.two_le _))

/-- The size m_p in Spectral 3560–3564. -/
def gridSize (b : ℕ) (p : Nat.Primes) : ℕ :=
  p.val ^ Nat.find (grid_power_exists b p)

theorem grid_size_least (b : ℕ) (p : Nat.Primes) :
    (∃ a : ℕ, 1 ≤ a ∧ gridSize b p = p.val ^ a) ∧
    b ^ 2 ≤ gridSize b p ∧
    ∀ a : ℕ, 1 ≤ a → b ^ 2 ≤ p.val ^ a → gridSize b p ≤ p.val ^ a := by
  have h := Nat.find_spec (grid_power_exists b p)
  exact ⟨⟨_,h.1,rfl⟩,h.2,fun a ha he =>
    Nat.pow_le_pow_right p.property.pos (Nat.find_min' (grid_power_exists b p) ⟨ha,he⟩)⟩

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {b : ℕ}

/-- Take P to be the subtype of a nonempty finite set of primes and p its inclusion. -/
theorem prime_alphabet (hb : 2 ≤ b) (p : P → Nat.Primes) :
    let m := gridSize b ∘ p
    (∃ ζ : P → ℂ, (∀ i, IsPrimitiveRoot (ζ i) (m i - 1)) ∧
      Moments (alphabet m ζ) (bias m)) ∧
    0 ≤ bias m ∧ bias m ≤ 1 ∧ bias m ≤ 1 / (b : ℝ)^2 := by
  intro m
  have hm : ∀ i, b ^ 2 ≤ m i := fun i => (grid_size_least b (p i)).2.1
  exact ⟨alphabet_realized hb hm,bias_bounds hb hm⟩

theorem prime_embedded {K : Type} [Field K] {w : P → K} (σ : K →+* ℂ)
    (hb : 2 ≤ b) (p : P → Nat.Primes)
    (hw : ∀ i, IsPrimitiveRoot (w i) (gridSize b (p i) - 1)) :
    let m := gridSize b ∘ p
    Moments (alphabet m (fun i => σ (w i))) (bias m) ∧
    0 ≤ bias m ∧ bias m ≤ 1 ∧ bias m ≤ 1 / (b : ℝ)^2 := by
  intro m
  have hm : ∀ i, b ^ 2 ≤ m i := fun i => (grid_size_least b (p i)).2.1
  exact ⟨alphabet_embedded σ hb hm hw,bias_bounds hb hm⟩

end
end Erdos366.Noise
