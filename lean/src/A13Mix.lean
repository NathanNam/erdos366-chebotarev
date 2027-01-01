import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos366.Prices.Laws

open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {X : Type*} {I : Type} [Fintype I]

/-- With only a uniform lower bound one rounds *up*.  The contribution of
each rounding error has a uniform lower bound even for unbounded costs. -/
theorem test_nonnegative (f : X → I → ℝ) (hl : ∃ C : ℝ, ∀ x i, -C ≤ f x i)
    (hn : ∀ n : I → ℕ, ∃ x, ∑ i, (n i : ℝ) * f x i ≤ 0)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {a : ℝ} (ha : 0 < a) :
    ∃ x, ∑ i, w i * f x i < a := by
  obtain ⟨C,hC⟩ := hl
  obtain ⟨m,hm⟩ := exists_nat_gt ((Fintype.card I : ℝ) * |C| / a)
  let n (i : I) := ⌈(m : ℝ) * w i⌉₊
  obtain ⟨x,hx⟩ := hn n
  refine ⟨x, ?_⟩
  by_contra! h
  have hma := (div_lt_iff₀ ha).mp hm
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)
  have hk (i : I) : (m : ℝ) * (w i * f x i) ≤ (n i : ℝ) * f x i + |C| := by
    have h0 : (m : ℝ) * w i ≤ (n i : ℝ) := Nat.le_ceil _
    have h1 : (n i : ℝ) < m * w i + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hw i))
    have h2 : -|C| ≤ f x i := le_trans (neg_le_neg (le_abs_self C)) (hC x i)
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h0)
    have h4 := mul_le_mul_of_nonneg_right h1.le (abs_nonneg C)
    linarith only [h3,h4]
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hk i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hd
  linarith only [hd,ht,hma,hx]

/-- Simultaneous slack on a finite list of tests, obtained using only
the tests at nonnegative integer multiplicities. -/
theorem approx_mix (f : X → I → ℝ) (hl : ∃ C : ℝ, ∀ x i, -C ≤ f x i)
    (hn : ∀ n : I → ℕ, ∃ x, ∑ i, (n i : ℝ) * f x i ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u ∈ convexHull ℝ (Set.range f), ∀ i, u i < ε := by
  let U := {u : I → ℝ | ∀ i, u i < ε}
  have hc : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    exact convex_Iio (𝕜 := ℝ) ε (show x i ∈ Set.Iio ε from hx i)
      (show y i ∈ Set.Iio ε from hy i) ha hb hab
  have ho : IsOpen U := by
    have he : U = ⋂ i, {u : I → ℝ | u i < ε} := by ext; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  by_contra h
  have hd : Disjoint U (convexHull ℝ (Set.range f)) :=
    Set.disjoint_left.mpr (fun _ hu hv => h ⟨_,hv,hu⟩)
  obtain ⟨g,a,hu,hv⟩ := geometric_hahn_banach_open hc ho (convex_convexHull ℝ _) hd
  have ha : 0 < a := by
    simpa only [map_zero] using hu 0 (fun _ => hε)
  let w (i : I) := g (Pi.single i 1)
  have hw (i : I) : 0 ≤ w i := by
    by_contra! hi
    let t := a / w i
    have ht : t < 0 := div_neg_of_pos_of_neg ha hi
    have hm : t • (Pi.single i 1 : I → ℝ) ∈ U := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split
      · simpa using ht.trans hε
      · simpa using hε
    have hh := hu _ hm
    rw [map_smul,smul_eq_mul] at hh
    have he : t * w i = a := div_mul_cancel₀ _ hi.ne
    exact (ne_of_lt hh) he
  obtain ⟨x,hx⟩ := test_nonnegative f hl hn w hw ha
  have he : g (f x) = ∑ i, w i * f x i := by
    calc
      _ = g (∑ i, Pi.single i (f x i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsi : (Pi.single i (f x i) : I → ℝ) = f x i • Pi.single i 1 := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [hsi, map_smul, smul_eq_mul, mul_comm]
  exact (not_lt.mpr (hv (f x) (subset_convexHull ℝ _ ⟨x,rfl⟩))) (he ▸ hx)

/-- A finite common probability vector. -/
theorem finite_mix (f : X → I → ℝ) (hl : ∃ C : ℝ, ∀ x i, -C ≤ f x i)
    (hn : ∀ n : I → ℕ, ∃ x, ∑ i, (n i : ℝ) * f x i ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset X) (w : X → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x) = 1 ∧
      ∀ i, (∑ x ∈ s, w x * f x i) < ε := by
  obtain ⟨u,hu,h⟩ := approx_mix f hl hn ε hε
  rw [convexHull_range_eq_exists_affineCombination] at hu
  obtain ⟨s,w,hw,hs,rfl⟩ := hu
  refine ⟨s,w,hw,hs,fun i => ?_⟩
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hs, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using h i

/-- In finite dimension Carathéodory bounds the number of samples,
so the space of feasible mixtures is a finite union of compact images. -/
theorem compact_test_hull {B : Set (I → ℝ)} (hc : IsCompact B) :
    IsCompact (convexHull ℝ B) := by
  let D := Module.finrank ℝ (I → ℝ) + 1
  let weights (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hwk (n : ℕ) : IsCompact (weights n) := by
    have he : weights n = Set.Icc (0 : Fin n → ℝ) 1 ∩ {w | ∑ i, w i = 1} := by
      ext w
      exact ⟨fun h => ⟨⟨h.1,fun i => (Finset.single_le_sum
          (f := w) (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  let domain (n : ℕ) := weights n ×ˢ
    Set.univ.pi (fun _ : Fin n => B)
  let blend (n : ℕ) (y : (Fin n → ℝ) × (Fin n → I → ℝ)) :=
    ∑ j, y.1 j • y.2 j
  have hk (n : ℕ) : IsCompact ((blend n) '' domain n) := by
    have h1 : IsCompact (domain n) :=
      (hwk n).prod (isCompact_univ_pi (fun _ => hc))
    refine h1.image ?_
    unfold blend
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp continuous_fst).smul
      ((continuous_apply j).comp continuous_snd)
  have he : convexHull ℝ B = ⋃ n ∈ Finset.range (D+1), (blend n) '' domain n := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,ft,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hn : Fintype.card ι ≤ D := hi.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _))
      refine Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le hn), (w ∘ e, z ∘ e), ?_, ?_⟩⟩
      · exact ⟨⟨fun i => (hw _).le, (Equiv.sum_comp e w).trans hs⟩,
          fun i _ => hz ⟨e i,rfl⟩⟩
      · exact (Equiv.sum_comp e (fun j => w j • z j)).trans he
    · intro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_,⟨w,z⟩,⟨hw,hz⟩,he⟩ := Set.mem_iUnion.mp hn
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i trivial) he
  rw [he]
  exact Finset.isCompact_biUnion _ (fun n _ => hk n)

/-- Compactness of the attainable cost vectors removes the slack.
No topology on the sample type is required. -/
theorem exact_in_hull (f : X → I → ℝ) (hc : IsCompact (Set.range f))
    (hn : ∀ n : I → ℕ, ∃ x, ∑ i, (n i : ℝ) * f x i ≤ 0) :
    ∃ u ∈ convexHull ℝ (Set.range f), ∀ i, u i ≤ 0 := by
  obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
  have hl : ∃ C : ℝ, ∀ x i, -C ≤ f x i := by
    refine ⟨C,fun x i => ?_⟩
    have h := (norm_le_pi_norm (f x) i).trans (hC _ ⟨x,rfl⟩)
    rw [Real.norm_eq_abs] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  let Q := Set.Ioi (0 : ℝ)
  let U (t : Q) := ⋂ i, {u : I → ℝ | u i ≤ t.val}
  have hs (t : Q) : IsClosed (U t) := isClosed_iInter fun i =>
    isClosed_le (continuous_apply i) continuous_const
  have hm (s : Finset Q) : (convexHull ℝ (Set.range f) ∩ ⋂ t ∈ s, U t).Nonempty := by
    let d : Q := ⟨1,show (0 : ℝ) < 1 from one_pos⟩
    let m := (insert d s).min' (Finset.insert_nonempty d s)
    obtain ⟨u,hu,h⟩ := approx_mix f hl hn m.val m.property
    refine ⟨u,hu,Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun ht =>
      Set.mem_iInter.mpr fun i => ?_⟩
    have hmt : m ≤ t := Finset.min'_le _ _ (Finset.mem_insert_of_mem ht)
    exact (h i).le.trans hmt
  obtain ⟨u,hu,h⟩ := (compact_test_hull hc).inter_iInter_nonempty U hs hm
  refine ⟨u,hu,fun i => ?_⟩
  by_contra! hi
  let t : Q := ⟨u i / 2, half_pos hi⟩
  have he : u i ≤ u i / 2 := Set.mem_iInter.mp (Set.mem_iInter.mp h t) i
  exact (not_lt.mpr he) (half_lt_self hi)

/-- One finite probability vector satisfies all the inequalities exactly. -/
theorem exact_mix (f : X → I → ℝ) (hc : IsCompact (Set.range f))
    (hn : ∀ n : I → ℕ, ∃ x, ∑ i, (n i : ℝ) * f x i ≤ 0) :
    ∃ (s : Finset X) (w : X → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x) = 1 ∧
      ∀ i, (∑ x ∈ s, w x * f x i) ≤ 0 := by
  obtain ⟨u,hu,h⟩ := exact_in_hull f hc hn
  rw [convexHull_range_eq_exists_affineCombination] at hu
  obtain ⟨s,w,hw,hs,rfl⟩ := hu
  refine ⟨s,w,hw,hs,fun i => ?_⟩
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hs, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using h i

end
end Erdos366.Prices.Laws
