import LiftRows

/-! A common packet mesh makes the logarithm of the level determinant
integrable. Equality of the packet and output orders on each cell is
essential for comparing the active index types. The choice of change of
basis may still differ between frequencies of the cell. -/
namespace Global366.SlotEnergy.Component
open NumberField GainLink.Packet MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {K : Type} [Field K] [NumberField K] {P S : Type}
  [Fintype P] [Fintype S] {n : ℕ}
  {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

private theorem det_congr {I V : Type} [Fintype I] [AddCommGroup V] [Module K V]
    {p p' : P → ℕ} {o o' : I → ℕ}
    (b : ℕ) (x : P → V) {y y' : I → V}
    (A : RowBasis K (atLevel p x b) (atLevel o y b))
    (B : RowBasis K (atLevel p' x b) (atLevel o' y' b))
    (τ : K →ₐ[ℚ] ℂ) (hp : p = p') (ho : o = o') (hy : y = y') :
    ‖τ A.determinant‖ = ‖τ B.determinant‖ := by
  subst p' o' y'
  exact A.determinant_norm B τ rfl rfl

theorem slotLog_same (r : RowSystem K P S n q f) (g : Aut K)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hp : ∀ j, q j g u = q j g v)
    (ho : finalOrders f n g u = finalOrders f n g v)
    (hr : r.finalRows g u = r.finalRows g v) :
    r.slotLog g u = r.slotLog g v := by
  have he : (fun j => q j g u) = fun j => q j g v := funext hp
  unfold RowSystem.slotLog
  rw [he]
  apply sum_congr rfl
  intro k _
  have hk := Nat.succ_pos k
  simp only [RowSystem.avgLog,RowSystem.levelDet,dite_eq_left hu,dite_eq_left hv,dite_eq_left hk]
  apply congrArg (· / (Module.finrank ℚ K : ℝ))
  apply sum_congr rfl
  intro τ _
  apply congrArg Real.log
  exact det_congr (k+1) r.packetRows (r.basis g u hu (k+1) hk)
    (r.basis g v hv (k+1) hk) τ he ho hr

theorem reciprocal_cell {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℝ) :
    IntegrableOn (fun t : ℝ => c / t^2) (Set.Ico a b) ∧
    (∫ t in Set.Ico a b, c / t^2) = c * (1/a - 1/b) := by
  constructor
  · have hc : ContinuousOn (fun t : ℝ => c / t^2) (Set.Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun _ ht => (pow_pos (ha.trans_le ht.1) 2).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have he (t : ℝ) : c / t^2 = c * t^(-2:ℤ) := by
      rw [div_eq_mul_inv, zpow_neg]
      rfl
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, integral_zpow
      (Or.inr ⟨by decide, Set.notMem_uIcc_of_lt ha (ha.trans hab)⟩)]
    norm_num
    left; ring

variable (D : Mesh) (r : RowSystem K P S n q f)
  (hp : ∀ j, D.Step (q j))
  (ho : ∀ g m, m < D.N → ∀ u ∈ Set.Ico (D.z m) (D.z (m+1)),
    finalOrders f n g u = finalOrders f n g (D.z m))
  (hf : ∀ s, D.Step (f s))
  (hr : ∀ g m, m < D.N → ∀ u ∈ Set.Ico (D.z m) (D.z (m+1)),
    r.finalRows g u = r.finalRows g (D.z m))

theorem step_integral (v : ℝ → ℝ)
    (hs : ∀ m, m < D.N → ∀ u ∈ Set.Ico (D.z m) (D.z (m+1)), v u = v (D.z m))
    (hzv : ∀ t, 0 < t → t ∉ Set.Ico (D.z 0) (D.z D.N) → v t = 0) :
    IntegrableOn (fun u => v u/u^2) (Set.Ioi (0:ℝ)) ∧
    (∫ u in Set.Ioi (0:ℝ), v u/u^2) =
      ∑ m ∈ range D.N, v (D.z m) * (1/D.z m - 1/D.z (m+1)) := by
  let F := fun u => v u / u^2
  have ha (m : ℕ) (hm : m ≤ D.N) : D.z 0 ≤ D.z m :=
    D.increasing.monotoneOn (Nat.zero_le _) hm (Nat.zero_le _)
  have hm (m : ℕ) (hw : m < D.N) : D.z m < D.z (m+1) :=
    D.increasing (show m ≤ D.N from hw.le) (show m+1 ≤ D.N from hw) (Nat.lt_succ_self m)
  have hd (m : ℕ) (hw : m < D.N) : IntegrableOn F (Set.Ico (D.z m) (D.z (m+1))) ∧
      (∫ u in Set.Ico (D.z m) (D.z (m+1)), F u) =
        v (D.z m) * (1/D.z m - 1/D.z (m+1)) := by
    have he : Set.EqOn F (fun t => v (D.z m) / t^2) (Set.Ico (D.z m) (D.z (m+1))) :=
      fun t ht => congrArg (· / t^2) (hs m hw t ht)
    rw [integrableOn_congr_fun he measurableSet_Ico, setIntegral_congr_fun measurableSet_Ico he]
    exact reciprocal_cell (D.positive.trans_le (ha m hw.le)) (hm m hw) _
  have hi (m : ℕ) (hw : m < D.N) : IntervalIntegrable F volume (D.z m) (D.z (m+1)) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (hm m hw).le).mpr (hd m hw).1
  have hoff (t : ℝ) (ht : 0 < t) (hz : t ∉ Set.Ico (D.z 0) (D.z D.N)) : F t = 0 := by
    simp [F,hzv t ht hz]
  constructor
  · have hwhole (m : ℕ) (hw : m ≤ D.N) : IntervalIntegrable F volume (D.z 0) (D.z m) := by
      induction m with
      | zero => simp
      | succ m ih => exact (ih (by omega)).trans (hi m hw)
    have hI := (intervalIntegrable_iff_integrableOn_Ico_of_le (ha D.N le_rfl)).mp
      (hwhole D.N le_rfl)
    refine (hI.integrable_indicator measurableSet_Ico).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro t ht
    by_cases hz : t ∈ Set.Ico (D.z 0) (D.z D.N)
    · exact Set.indicator_of_mem hz F
    · rw [Set.indicator_of_notMem hz F]
      exact (hoff t ht hz).symm
  · have he : (∫ t in Set.Ioi (0:ℝ), F t) = ∫ t in Set.Ico (D.z 0) (D.z D.N), F t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      · exact fun _ ht => D.positive.trans_le ht.1
      exact fun t ht => hoff t ht.1 ht.2
    change (∫ t in Set.Ioi (0:ℝ), F t) = _
    rw [he, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (ha D.N le_rfl),
        ← intervalIntegral.sum_integral_adjacent_intervals hi]
    apply sum_congr rfl
    intro m hw
    rw [intervalIntegral.integral_of_le (hm m (mem_range.mp hw)).le,
        ← integral_Ico_eq_integral_Ioc]
    exact (hd m (mem_range.mp hw)).2

section
include hp ho hr

theorem slotLog_cells (g : Aut K) :
    IntegrableOn (fun u => r.slotLog g u/u^2) (Set.Ioi (0:ℝ)) ∧
    (∫ u in Set.Ioi (0:ℝ), r.slotLog g u/u^2) =
      ∑ m ∈ range D.N, r.slotLog g (D.z m) * (1/D.z m - 1/D.z (m+1)) := by
  apply step_integral D
  · intro m hw t ht
    have hz := D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hw.le (Nat.zero_le _))
    exact slotLog_same r g (hz.trans_le ht.1) hz
      (fun j => (hp j).on_cell g m hw t ht) (ho g m hw t ht) (hr g m hw t ht)
  · intro t ht hz
    have hs : univ.sup (fun j => q j g t) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le fun j _ => le_of_eq ((hp j).off_grid g t ht hz)
    simp [RowSystem.slotLog,hs]

theorem integrable_logdet : r.IntegrableLogdet :=
  fun g => (slotLog_cells D r hp ho hr g).1

theorem logdet_cells : r.logdet =
    ∑ g, ∑ m ∈ range D.N, r.slotLog g (D.z m) * (1/D.z m - 1/D.z (m+1)) :=
  sum_congr rfl fun g _ => (slotLog_cells D r hp ho hr g).2

end

/-- The counts at all positive cuts determine a sorted list, including
the entries of order zero. -/
private theorem mono_orders_le {m : ℕ} {a b : Fin m → ℕ}
    (ha : Monotone a) (hb : Monotone b) (hc : ∀ k : ℕ, 0 < k →
      (∑ i, if k ≤ a i then (1:ℝ) else 0) = ∑ i, if k ≤ b i then (1:ℝ) else 0)
    (i : Fin m) : a i ≤ b i := by
  by_contra! h
  apply (hc (a i) (Nat.zero_le _ |>.trans_lt h)).not_gt
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : a i ≤ b j
    · have hij : i < j := lt_of_not_ge fun hji => h.not_ge (hj.trans (hb hji))
      simp [hj,ha hij.le]
    · by_cases ht : a i ≤ a j <;> simp [hj,ht]
  · exact ⟨i,mem_univ _,by simp [h.not_ge]⟩

include r in
/-- After subtracting the scalar counts, the symmetric orders are
nondecreasing along the monomial indices and recoverable without any
further assumption on how the input mesh meets the trace profile. -/
theorem finalOrders_same (g : Aut K) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hq : ∀ j, q j g u = q j g v) (hf : ∀ s, f s g u = f s g v) :
    finalOrders f n g u = finalOrders f n g v := by
  let a (t : ℝ) (i : Fin (n+1)) := finalOrders f n g t (.inl i)
  have ha (t : ℝ) : Monotone (a t) := by
    intro i j hij
    simp only [a,finalOrders,Sum.elim_inl,Orders.order]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (show i.val ≤ j.val from hij)) _
  have hc (k : ℕ) (hk : 0 < k) :
      (∑ i, if k ≤ a u i then (1:ℝ) else 0) = ∑ i, if k ≤ a v i then (1:ℝ) else 0 := by
    have counts (t : ℝ) (ht : 0 < t) :
        (∑ j, if k ≤ q j g t then (1:ℝ) else 0) =
        (∑ i, if k ≤ a t i then (1:ℝ) else 0) + ∑ s, if k ≤ f s g t then (1:ℝ) else 0 := by
      let d := r.basis g t ht k hk
      have he := GainLink.level_count_of_span (fun j => q j g t) (finalOrders f n g t) k
        _ _ d.independent d.independent_new d.span_eq
      rw [Fintype.sum_sum_type] at he
      exact he
    have he := counts u hu
    simp_rw [hq,hf] at he
    exact add_right_cancel (he.symm.trans (counts v hv))
  funext i
  cases i with
  | inl j =>
    exact le_antisymm (mono_orders_le (ha u) (ha v) hc j)
      (mono_orders_le (ha v) (ha u) (fun k hk => (hc k hk).symm) j)
  | inr s => exact hf s

section
include r hp hf

theorem orders_steps (g : Aut K) (m : ℕ) (hm : m < D.N)
    (u : ℝ) (hu : u ∈ Set.Ico (D.z m) (D.z (m+1))) :
    finalOrders f n g u = finalOrders f n g (D.z m) := by
  have hz : 0 < D.z m :=
    D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hm.le (Nat.zero_le _))
  exact finalOrders_same r g (hz.trans_le hu.1) hz (fun j => (hp j).on_cell g m hm u hu)
    (fun s => (hf s).on_cell g m hm u hu)

include hr
theorem integrable_steps : r.IntegrableLogdet :=
  integrable_logdet D r hp (orders_steps D r hp hf) hr

theorem logdet_steps : r.logdet =
    ∑ g, ∑ m ∈ range D.N, r.slotLog g (D.z m) * (1/D.z m - 1/D.z (m+1)) :=
  logdet_cells D r hp (orders_steps D r hp hf) hr

end

open GainLink

private theorem piece_zero {u : ℝ} (x y : K) (g : Aut K)
    (ho : ∀ i < n+1, Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i = 0) :
    piece x y n g u = 0 := by
  have he : levelsLog n (orderAt (1/u)) (Trace.cut 192 u).toNat = fun _ => 0 := by
    funext z
    unfold levelsLog
    refine sum_eq_zero fun b _ => sum_eq_zero fun i hi => ?_
    rw [ho i (mem_range.mp hi)]
    simp
  rw [piece,he]
  simp [archAvg]

section
include r hp hf

/-- The metric target admits the same quadrature as the determinant,
including when the mesh extends outside the original trace band. -/
theorem metric_cells (x y : K) (w : Shears K) :
    metricInfinity x y n w =
      ∑ g, ∑ m ∈ range D.N, piece x y n g (D.z m) * (1/D.z m - 1/D.z (m+1)) := by
  let v := fun u => ∑ g : Aut K, piece x y n g u
  have step (m : ℕ) (hm : m < D.N) (u : ℝ) (hu : u ∈ Set.Ico (D.z m) (D.z (m+1))) :
      v u = v (D.z m) := by
    apply sum_congr rfl
    intro g _
    have he : levelsLog n (orderAt (1/u)) (Trace.cut 192 u).toNat =
        levelsLog n (orderAt (1/D.z m)) (Trace.cut 192 (D.z m)).toNat := by
      funext z
      unfold levelsLog
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i hi
      have ho : Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i =
          Orders.order n (orderAt (1/D.z m)) (Trace.cut 192 (D.z m)).toNat i :=
        congrFun (orders_steps D r hp hf g m hm u hu) (.inl ⟨i,mem_range.mp hi⟩)
      rw [ho]
    rw [piece,piece,he]
  have hoff (u : ℝ) (hu : 0 < u) (hz : u ∉ Set.Ico (D.z 0) (D.z D.N)) : v u = 0 := by
    apply sum_eq_zero
    intro g _
    apply piece_zero
    intro i hi
    by_contra h
    let idx : Coord n S := .inl ⟨i,hi⟩
    have hi' : 1 ≤ finalOrders f n g u idx := Nat.pos_of_ne_zero h
    let j := (r.basis g u hu 1 Nat.one_pos).reindex ⟨idx,hi'⟩
    exact Nat.not_succ_le_zero _ (j.property.trans (le_of_eq ((hp j.val).off_grid g u hu hz)))
  have he : (∫ t in Set.Ioi (0:ℝ), v t/t^2) = infinity x y n := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun _ ht => zero_lt_one.trans_le ht.1
    intro t ht
    have hz : Trace.cut 192 t = 0 := by
      by_contra h
      exact ht.2 (Trace.cut_support h)
    have ha : orderAt (1/t) = 0 := by
      have ho := Trace.order_le_twice (by norm_num : (5:ℝ) ≤ 192) ht.1
      rw [hz] at ho
      omega
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro g _
    apply piece_zero
    intro i _
    rw [ha,hz]
    simp [Orders.order,Orders.offset]
  rw [metricInfinity_eq,← he,(step_integral D v step hoff).2]
  simp only [v,sum_mul]
  rw [sum_comm]

include hr
theorem metric_gap (x y : K) (w : Shears K) :
    r.logdet - metricInfinity x y n w =
      ∑ g, ∑ m ∈ range D.N, (r.slotLog g (D.z m) - piece x y n g (D.z m)) *
        (1/D.z m - 1/D.z (m+1)) := by
  rw [logdet_steps D r hp hf hr,metric_cells D r hp hf x y w]
  simp only [sub_mul,sum_sub_distrib]

theorem metric_gap_upper (x y : K) (w : Shears K) (ε : ℝ)
    (hε : ∀ g m, m < D.N → r.slotLog g (D.z m) - piece x y n g (D.z m) ≤ ε) :
    r.logdet - metricInfinity x y n w ≤
      (Fintype.card (Aut K) : ℝ) * (ε * (1/D.z 0 - 1/D.z D.N)) := by
  rw [metric_gap D r hp hf hr x y w]
  have hsum : (∑ m ∈ range D.N, (1/D.z m - 1/D.z (m+1))) = 1/D.z 0 - 1/D.z D.N := by
    rw [← neg_sub (1/D.z D.N)]
    rw [← sum_range_sub (fun m => 1/D.z m) D.N,← sum_neg_distrib]
    simp only [neg_sub]
  calc
    _ ≤ ∑ _g : Aut K, ∑ m ∈ range D.N, ε * (1/D.z m - 1/D.z (m+1)) := by
      apply sum_le_sum
      intro g _
      apply sum_le_sum
      intro m hm
      have hm' := mem_range.mp hm
      have ha := D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hm'.le (Nat.zero_le _))
      have hb := D.increasing.monotoneOn hm'.le (show m+1 ≤ D.N from hm') (Nat.le_succ _)
      exact mul_le_mul_of_nonneg_right (hε g m hm') (sub_nonneg.mpr (one_div_le_one_div_of_le ha hb))
    _ = _ := by rw [← mul_sum,hsum,sum_const,card_univ,nsmul_eq_mul]

end

variable [IsGalois ℚ K] {x y : K} {L : Type} [Fintype L]

/-- Uniform control on the finite mesh bounds the determinant contribution
to the metric error. The operator charge remains separate. -/
theorem presentation_gap (d : Presentation x y P S L n) (h : d.Regular) (ε : ℝ)
    (hε : ∀ g m, m < d.mesh.N →
      d.rows.slotLog g (d.mesh.z m) - piece x y n g (d.mesh.z m) ≤ ε) :
    d.rows.logdet - metricInfinity x y n (fun _ _ _ => 0) ≤
      (Module.finrank ℚ K : ℝ) * (ε * (1/d.mesh.z 0 - 1/d.mesh.z d.mesh.N)) := by
  have h' := metric_gap_upper d.mesh d.rows d.step d.scalarStep h x y (fun _ _ _ => 0) ε hε
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at h'
  exact h'

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.slotLog_same
#print axioms Global366.SlotEnergy.Component.reciprocal_cell
#print axioms Global366.SlotEnergy.Component.integrable_logdet
#print axioms Global366.SlotEnergy.Component.logdet_cells
#print axioms Global366.SlotEnergy.Component.finalOrders_same
#print axioms Global366.SlotEnergy.Component.orders_steps
#print axioms Global366.SlotEnergy.Component.integrable_steps
#print axioms Global366.SlotEnergy.Component.logdet_steps
#print axioms Global366.SlotEnergy.Component.metric_cells
#print axioms Global366.SlotEnergy.Component.metric_gap
#print axioms Global366.SlotEnergy.Component.metric_gap_upper
#print axioms Global366.SlotEnergy.Component.presentation_gap
