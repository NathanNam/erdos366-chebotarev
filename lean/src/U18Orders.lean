import T18Source

namespace Erdos366.Embedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag Erdos366.Transport
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

open MeasureTheory Finset
variable [Fintype ι] (D : Transport.Data p E ι m)

def originalOrders (t : ℝ) : ℝ :=
  ∑ i, (D.active i).indicator (fun _ => (D.q i : ℝ)) t

omit [NumberField E] in
theorem orders_integrable :
    IntegrableOn (fun t => originalOrders D t / t) (Set.Ioi (0 : ℝ)) := by
  classical
  obtain ⟨l,h,hl,hb⟩ := D.support
  have eq : (fun t => originalOrders D t / t) = fun t =>
      ∑ i, (D.active i).indicator (fun z => (D.q i:ℝ) / z) t := by
    funext t
    rw [originalOrders,sum_div]
    refine sum_congr rfl fun i _ => ?_
    by_cases he : t ∈ D.active i <;> simp [he]
  rw [eq]
  apply Integrable.integrableOn
  refine integrable_finsetSum _ fun i _ => ?_
  have hi : ContinuousOn (fun z => (D.q i:ℝ) / z) (Set.Icc l h) :=
    continuous_const.continuousOn.div continuous_id.continuousOn
      (fun _ ht => (hl.trans_le ht.1).ne')
  exact (hi.integrableOn_Icc.mono_set (hb i)).integrable_indicator (D.measurable i)

omit [NumberField E] [Fintype ι] in
theorem order_window (a : ℝ) (ha : 0 < a) :
    ∃ (s : ℤ) (N : ℕ), ∀ i, D.active i ⊆
      Set.Ico ((p.val:ℝ)^s*a) ((p.val:ℝ)^(s+(N:ℤ))*a) := by
  obtain ⟨l,h,hl,hb⟩ := D.support
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (h/a) (a/l)) hp
  rw [max_lt_iff,div_lt_iff₀ ha,div_lt_iff₀ hl] at hn
  refine ⟨-(n:ℤ),2*n,fun i t ht => ?_⟩
  rw [show -(n:ℤ) + ((2*n:ℕ):ℤ) = (n:ℤ) by omega,zpow_neg,zpow_natCast]
  exact ⟨((inv_mul_lt_iff₀ (by positivity)).mpr hn.2).le.trans (hb i ht).1,
    (hb i ht).2.trans_lt hn.1⟩

omit [NumberField E] [Fintype ι] in
theorem order_shift (a : ℝ) (ha : 0 < a) (s : ℤ) (N : ℕ)
    (hs : ∀ i, D.active i ⊆ Set.Ico ((p.val:ℝ)^s*a) ((p.val:ℝ)^(s+(N:ℤ))*a))
    (u : ℝ) (hu : u ∈ Set.Ico a (p.val*a)) (x : aligned D u) :
    s ≤ x.val.1 ∧ x.val.1 < s + N := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hm : 0 < (p.val:ℝ) := zero_lt_one.trans hp
  have ht : (p.val:ℝ)^x.val.1 * u ∈ Set.Ico ((p.val:ℝ)^s*a) ((p.val:ℝ)^(s+(N:ℤ))*a) :=
    hs x.val.2 x.property
  constructor
  · by_contra! h
    have hh := mul_lt_mul_of_pos_left hu.2 (zpow_pos hm x.val.1)
    rw [← mul_assoc,← zpow_add_one₀ hm.ne'] at hh
    exact ht.1.not_gt (hh.trans_le (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ hp.le (by omega)) ha.le))
  · by_contra! h
    exact ht.2.not_ge (mul_le_mul (zpow_le_zpow_right₀ hp.le h) hu.1 ha.le (zpow_pos hm _).le)

end
end Erdos366.Embedding
