import U68Entry
namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]


/-- Complete a simple band without deleting a single point of the
input. The added points are taken only from the standard interval. -/
theorem complete_band {q : ℝ} (hq : 1 < q) (hb : IsBand b) (hi : SimpleBand q b) :
    ∃ c : Set ℝ, b ⊆ c ∧ c ⊆ b ∪ Ico 1 q ∧ IsBand c ∧ SimpleBand q c ∧
      (∀ᵐ z ∂logHaar, ∃ i : ℤ, q^i*z ∈ c) := by
  let orbit := ⋃ i : ℤ, (fun z => q^i*z) ⁻¹' b
  have hm : MeasurableSet orbit :=
    MeasurableSet.iUnion fun i => hb.measurable.preimage (measurable_const.mul measurable_id)
  let c := b ∪ (Ico 1 q \ orbit)
  have hq0 := zero_lt_one.trans hq
  have ho (i j : ℤ) (z : ℝ) (h : q^i*z ∈ b) : q^j*z ∈ orbit := by
    apply mem_iUnion.mpr
    refine ⟨i-j,?_⟩
    change q^(i-j)*(q^j*z) ∈ b
    rwa [← mul_assoc,← zpow_add₀ hq0.ne',sub_add_cancel]
  refine ⟨c,subset_union_left,union_subset_union_right _ sdiff_subset,
    hb.union ((isBand_Ico zero_lt_one q).subset sdiff_subset (measurableSet_Ico.diff hm)),?_,?_⟩
  · filter_upwards [hi,logHaar_ae_pos] with z hu hz i j h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact hu i j h1 h2
    · exact (h2.2 (ho i j z h1)).elim
    · exact (h1.2 (ho j i z h2)).elim
    · exact unique_interval hq hz h1.1 h2.1
  · filter_upwards [full_Ico hq] with z hz
    obtain ⟨i,hz⟩ := hz
    by_cases h : q^i*z ∈ orbit
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      refine ⟨j+i,Or.inl ?_⟩
      rw [zpow_add₀ hq0.ne',mul_assoc]
      exact hj
    · exact ⟨i,Or.inr ⟨hz,h⟩⟩

/-- One choice of precision handles the enlarged rectangle and all
earlier numerical energy bounds with parameter at most n₀. -/
theorem choose_precision (p₀ : Nat.Primes) (J n₀ l : ℕ) (X : ℝ) :
    ∃ n L m : ℕ, 1 ≤ n ∧ n₀ ≤ n ∧ l ≤ L ∧ J+n-1 ≤ L ∧ L < m ∧
      X ≤ top p₀ n L m ∧
      ∀ k ≤ n₀, ∀ r s, top p₀ k r s ≤ top p₀ k L m := by
  have hp : 0 < Real.log p₀.val := Real.log_pos (by exact_mod_cast p₀.prop.one_lt)
  obtain ⟨d,hd⟩ := exists_nat_gt (X / Real.log p₀.val)
  let n := d+n₀+1
  let L := l+J+n
  have hpow : n ≤ p₀.val^n :=
    (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left p₀.prop.two_le n)
  have hpow' : (n:ℝ) ≤ (p₀.val:ℝ)^n := by exact_mod_cast hpow
  have hn : n₀ ≤ n := by unfold n; omega
  have ht (k : ℕ) (hk : k ≤ n) :
      top p₀ k L (L+n) = (k:ℝ) * Real.log p₀.val := by
    rw [top,Nat.add_sub_cancel_left,min_eq_left ((Nat.cast_le.mpr hk).trans hpow')]
  refine ⟨n,L,L+n,by unfold n; omega,hn,by unfold L; omega,by unfold L; omega,
    by unfold n; omega,?_,?_⟩
  · rw [ht n le_rfl]
    exact ((div_lt_iff₀ hp).mp hd).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold n; omega)) hp.le)
  · intro k hk r s
    rw [ht k (hk.trans hn),top]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) hp.le

end
end Erdos366.Product
#check Erdos366.Product.complete_band
#print axioms Erdos366.Product.complete_band
#check Erdos366.Product.choose_precision
#print axioms Erdos366.Product.choose_precision
