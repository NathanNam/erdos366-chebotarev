import F22Total

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A : Type} [Field A] [CharZero A] {v : FinPlace ℚ} {t : ℝ}
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}

variable [Algebra.IsAlgebraic ℚ A]

/-- The shape and extended limit hold for every support point.
Finiteness and the corresponding real limit are almost sure for each test. -/
def FirstOrder (G : Functional circleWidth (trivAV A)) (ρ : PairLaws A) : Prop :=
  ∀ T : Test A,
    (∀ (v : FinPlace ℚ) (q : LocalPair A v 1), q ∈ (ρ v : Measure (LocalPair A v 1)).support →
      (∀ t, 0 < t → 0 ≤ priceLoss G T q t) ∧
      ConcaveOn ℝ (Set.Ioi 0) (priceLoss G T q) ∧
      MonotoneOn (priceLoss G T q) (Set.Ioi 0) ∧
      AntitoneOn (fun t => priceLoss G T q t / t) (Set.Ioi 0) ∧
      Tendsto (fun t => ENNReal.ofReal (priceLoss G T q t / t)) (𝓝[>] (0 : ℝ))
        (𝓝 (firstLoss G ρ T v q))) ∧
    (∀ v, Measurable (firstLoss G ρ T v) ∧
      ∀ᵐ q ∂(ρ v : Measure (LocalPair A v 1)), firstLoss G ρ T v q < ⊤ ∧
        Tendsto (fun t => priceLoss G T q t / t) (𝓝[>] (0 : ℝ))
          (𝓝 (firstLoss G ρ T v q).toReal)) ∧
    0 ≤ hInfinity T ∧
    (∑' v, ∫⁻ q, firstLoss G ρ T v q ∂(ρ v : Measure (LocalPair A v 1))) ≤
      ENNReal.ofReal (hInfinity T)

/-- Prices, Corollary 2.2, lines 998–1030. Only the indicated parts
of Theorem 1.3 are needed, for any one common choice of the laws. -/
theorem corollary_2_2 (hi : ImageLaws ρ) (hd : Dominates G ρ) (hb : Budget G ρ) :
    FirstOrder G ρ := by
  intro T
  obtain ⟨hs,hf⟩ := first_bound hi hd hb T
  refine ⟨?_,?_,height_nn hi hd hb T,hs⟩
  · intro v q hq
    obtain ⟨hm,ha⟩ := loss_mono hd T hq
    exact ⟨fun _ ht => loss_nonneg hd T hq ht,loss_concave G T q,hm,ha,first_limit hd T hq⟩
  · intro v
    refine ⟨first_measurable G ρ T v,?_⟩
    filter_upwards [hf v, support_ae hi v] with q hfin hq
    exact ⟨hfin,finite_right (fun _ ht => div_nonneg (loss_nonneg hd T hq ht) ht.le)
      (first_limit hd T hq) hfin⟩

theorem first_order_over_closure :
    ∃ (G : Functional circleWidth (trivAV (AlgebraicClosure ℚ)))
      (ρ : PairLaws (AlgebraicClosure ℚ)),
      Geometric G ∧ Marginals ρ ∧ ImageLaws ρ ∧ ScaleRule (AlgebraicClosure ℚ) ∧
      Dominates G ρ ∧ Budget G ρ ∧ FirstOrder G ρ := by
  obtain ⟨G,ρ,hg,hm,hi,hc,hd,hb⟩ := theorem_1_3
  exact ⟨G,ρ,hg,hm,hi,hc,hd,hb,corollary_2_2 hi hd hb⟩

theorem first_on_primes (h : FirstOrder G ρ) (T : Test A) :
    (∑' p : Nat.Primes, ∫⁻ q, firstLoss G ρ T (primeIndex.symm p) q
      ∂(ρ (primeIndex.symm p) : Measure (LocalPair A (primeIndex.symm p) 1))) ≤
      ENNReal.ofReal (hInfinity T) := by
  exact (primeIndex.symm.tsum_eq (fun v => ∫⁻ q, firstLoss G ρ T v q
    ∂(ρ v : Measure (LocalPair A v 1)))).trans_le (h T).2.2.2

/-- The countable-family step in Prices 1183–1187. This concludes
convergence of values, without claiming simultaneous finite derivatives
for all real placements. -/
theorem countable_values (h : FirstOrder G ρ) (v : FinPlace ℚ)
    {ι : Type*} [Countable ι] (T : ι → Test A) :
    ∀ᵐ q ∂(ρ v : Measure (LocalPair A v 1)), ∀ i,
      Tendsto (fun t => t * q.price.real ((T i).sites.map (t⁻¹ • ·)) (T i).entries)
        (𝓝[>] (0 : ℝ)) (𝓝 ((G.val (T i).sites (T i).entries).unbotD 0)) := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [((h (T i)).2.1 v).2] with q hq
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl := hq.2.mul ht
  rw [mul_zero] at hl
  have hc := (tendsto_const_nhds (x := (G.val (T i).sites (T i).entries).unbotD 0)).sub hl
  rw [sub_zero] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hpos
  exact (congrArg (fun x => (G.val (T i).sites (T i).entries).unbotD 0 - x)
    (div_mul_cancel₀ (priceLoss G (T i) q t) (show 0 < t from hpos).ne')).trans
      (sub_sub_cancel _ _)

end
end Erdos366.Prices.Laws
