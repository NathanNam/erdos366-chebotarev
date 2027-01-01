import T18Basis
import T18Volume
import T18BandLocal

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

/-- Each tag is a fixed original row occurrence on a measurable frequency set.
Different tags can carry the same coefficients on disjoint intervals. -/
structure Data (p : Nat.Primes) (E ι : Type) [Field E] (m : ℕ) where
  g : ι → Fontaine.Branch p E
  b : ι → Fin m → E
  q : ι → ℕ
  active : ι → Set ℝ
  measurable : ∀ i, MeasurableSet (active i)
  support : ∃ l h : ℝ, 0 < l ∧ ∀ i, active i ⊆ Set.Icc l h
  free : ∀ (t : ℝ), 0 < t → ∀ v : Fontaine.Branch p E,
    LinearIndependent E (fun i : {i // t ∈ active i ∧ g i = v} => b i.val)

variable (D : Data p E ι m)

def aligned (u : ℝ) : Set (ℤ × ι) :=
  {x | (p.val:ℝ)^x.1 * u ∈ D.active x.2}

omit [NumberField E] in
theorem bounded_shifts (a b : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ u ∈ Set.Icc a b, aligned D u ⊆ Set.Icc (-(N:ℤ)) (N:ℤ) ×ˢ Set.univ := by
  obtain ⟨l,h,hl,hb⟩ := D.support
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (h/a) (b/l)) hp
  rw [max_lt_iff,div_lt_iff₀ ha,div_lt_iff₀ hl] at hn
  refine ⟨n,?_⟩
  intro u hu x hx
  have he : (p.val:ℝ)^x.1 * u ∈ Set.Icc l h := hb x.2 hx
  have hu' := ha.trans_le hu.1
  refine ⟨⟨?_,?_⟩,Set.mem_univ _⟩
  · by_contra! ht
    have hh := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp.le ht.le) hu'.le
    rw [zpow_neg,zpow_natCast] at hh
    exact (not_lt.mpr (he.1.trans hh)) ((inv_mul_lt_iff₀ (by positivity)).mpr (hu.2.trans_lt hn.2))
  · by_contra! ht
    have hh := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp.le ht.le) hu'.le
    rw [zpow_natCast] at hh
    exact (hn.1.not_ge ((mul_le_mul_of_nonneg_left hu.1 (by positivity)).trans (hh.trans he.2)))

omit [NumberField E] in
theorem aligned_finite [Fintype ι] (u : ℝ) : (aligned D u).Finite := by
  by_cases hu : 0 < u
  · obtain ⟨n,hn⟩ := bounded_shifts D u u hu
    exact ((Set.finite_Icc _ _).prod Set.finite_univ).subset (hn u ⟨le_rfl,le_rfl⟩)
  obtain ⟨l,h,hl,hb⟩ := D.support
  apply Set.finite_empty.subset
  intro x hx
  have hh : (p.val:ℝ)^x.1 * u ∈ Set.Icc l h := hb x.2 hx
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hu))
    (hl.trans_le hh.1)).elim

end
end Erdos366.Transport
