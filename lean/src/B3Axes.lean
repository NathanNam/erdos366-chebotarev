import B3Cuts

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

namespace Cuts

/-- Prices, lines 1778–1789. The finite layout retains all finite legs,
including taps. The other r legs are cut independently at length n. -/
def axes [Fintype X] (L : Layout Plane X) {r : ℕ} (z : Fin r → Plane) :
    Cuts (X × (Fin r → ℕ)) where
  full := L.prod (Layout.pi fun i => Layout.atom (z i) ℕ)
  Box n := X × (Fin r → Fin n)
  ft _ := inferInstance
  lay n := L.prod (Layout.pi fun i => Layout.atom (z i) (Fin n))
  inc _ x := (x.1, fun i => (x.2 i).val)
  rel _ a i j := by
    apply and_congr Iff.rfl
    exact forall_congr' fun k => imp_congr_right fun _ => Fin.ext_iff
  cover x := by
    have h : ∀ᶠ n in atTop, ∀ i, x.2 i < n :=
      eventually_all.mpr fun i => eventually_gt_atTop (x.2 i)
    filter_upwards [h] with n hn
    exact ⟨(x.1, fun i => ⟨x.2 i, hn i⟩), rfl⟩
  sites := L.finite_supp.toFinset ∪ Finset.univ.image z
  contains n := by
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    refine (L.supp_prod _).trans (Set.union_subset_union (Set.Subset.refl _)
      ((Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)))
    exact (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem z (Finset.mem_univ i)))
  size x := ∑ i, (x.2 i : ℝ)
  nn _ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Uniform geometric mass, a property of the index set alone. -/
def Mass (C : Cuts X) : Prop := ∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧
  ∀ n, (∑ i : C.Box n, Real.exp (C.size (C.inc n i) * -t)) ≤ b

theorem axes_mass [Fintype X] (L : Layout Plane X) {r : ℕ} (z : Fin r → Plane) :
    (axes L z).Mass := by
  intro t ht
  let f (k : ℕ) := Real.exp ((k : ℝ) * -t)
  have hs : Summable f := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ht)
  let A := ∑' k, f k
  have hA : 0 ≤ A := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨(Fintype.card X : ℝ) * A ^ r + 1, by positivity, fun n => ?_⟩
  change (∑ x : X × (Fin r → Fin n), Real.exp ((∑ i, ((x.2 i).val : ℝ)) * -t)) ≤ _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Fin n) (fun _ j => f j.val)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  have h : (∑ j : Fin n, f j.val) ≤ A := by
    rw [Fin.sum_univ_eq_sum_range f n]
    exact hs.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h r) (Nat.cast_nonneg _))
    (le_add_of_nonneg_right zero_le_one)

variable {C : Cuts X} {E : Cuts Y}

theorem Mass.prod (hc : C.Mass) (he : E.Mass) : (C.prod E).Mass := by
  intro t ht
  obtain ⟨a,ha,hx⟩ := hc t ht
  obtain ⟨b,hb,hy⟩ := he t ht
  refine ⟨a*b, mul_pos ha hb, fun n => ?_⟩
  change (∑ i : C.Box n × E.Box n, Real.exp
    ((C.size (C.inc n i.1) + E.size (E.inc n i.2)) * -t)) ≤ _
  rw [Fintype.sum_prod_type]
  simp only [add_mul,Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul (hx n) (hy n) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ha.le

theorem Mass.pow (hc : C.Mass) (m : ℕ) : (C.pow m).Mass := by
  intro t ht
  obtain ⟨a,ha,hx⟩ := hc t ht
  refine ⟨a ^ m, pow_pos ha m, fun n => ?_⟩
  change (∑ i : Fin m → C.Box n, Real.exp ((∑ j, C.size (C.inc n (i j))) * -t)) ≤ _
  simp only [Finset.sum_mul, Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => C.Box n)
    (fun _ j => Real.exp (C.size (C.inc n j) * -t))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hx n) m

end Cuts


end
end Erdos366.Prices.Body
