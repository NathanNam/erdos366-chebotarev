import LiftRows

/-! At each cut the row lifts can be changed by arbitrary combinations of
earlier active blocks. The level determinant changes at most by a sign
coming from the choice of reindexing. -/
namespace Global366.SlotEnergy.Component
open Submodule GainLink.Packet MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K V I J : Type} [Field K] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module K V]

theorem earlier_sum (a : J → V) (p : J → ℕ) (t : ℕ) {v : V}
    (h : v ∈ span K {x | ∃ j, p j < t ∧ a j = x}) :
    ∃ c : J → K, (∀ j, t ≤ p j → c j = 0) ∧ ∑ j, c j • a j = v := by
  refine Submodule.span_induction (p:=fun w _ =>
    ∃ c : J → K, (∀ j, t ≤ p j → c j = 0) ∧ ∑ j, c j • a j = w) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j,hj,rfl⟩
    refine ⟨(fun k => if k = j then 1 else 0),?_,by simp [ite_smul]⟩
    intro k hk
    exact ite_eq_right (by intro e; subst k; exact (not_lt_of_ge hk) hj)
  · exact ⟨0,fun _ _ => rfl,by simp⟩
  · rintro u w _ _ ⟨c,hc,ec⟩ ⟨d,hd,ed⟩
    refine ⟨fun i => c i + d i,fun i hi => by simp [hc i hi,hd i hi],?_⟩
    simp_rw [add_smul,sum_add_distrib,ec,ed]
  · rintro k u _ ⟨c,hc,ec⟩
    refine ⟨(fun i => k * c i),fun i hi => by simp [hc i hi],?_⟩
    simp_rw [mul_smul,← Finset.smul_sum,ec]

theorem flag_unit_det (p : J → ℕ) (C : Matrix J J K)
    (h : ∀ i j, p i ≤ p j → C i j = 0) : (1 + C).det = 1 := by
  let b : J → ℕᵒᵈ := fun i => OrderDual.toDual (p i)
  have ht : (1+C).BlockTriangular b := by
    intro i j hji
    have hij : p i < p j := hji
    have hne : i ≠ j := ne_of_apply_ne p hij.ne
    simp [hne,h i j hij.le]
  rw [ht.det]
  refine Finset.prod_eq_one fun r _ => ?_
  have he : (1+C).toSquareBlock b r = 1 := by
    ext i j
    have hij : b i.val = b j.val := i.property.trans j.property.symm
    have hp : p i.val = p j.val := congrArg OrderDual.ofDual hij
    simp [Matrix.toSquareBlock_def,Matrix.one_apply,h i.val j.val hp.le,Subtype.ext_iff]
  rw [he,Matrix.det_one]

theorem lift_det_norm [Algebra ℚ K] {old old' : I → V} {a b : J → V}
    (D : RowBasis K old a) (E : RowBasis K old' b)
    (τ : K →ₐ[ℚ] ℂ) (ho : old = old') (p : J → ℕ)
    (h : ∀ i, b i - a i ∈ span K {x | ∃ j, p j < p i ∧ a j = x}) :
    ‖τ D.determinant‖ = ‖τ E.determinant‖ := by
  subst old'
  choose c hc he using fun i => earlier_sum a p (p i) (h i)
  let C : Matrix J J K := Matrix.of c
  let U := 1 + C
  have hd : U.det = 1 := flag_unit_det p C hc
  have hb (j : J) : b j = ∑ k, U j k • a k := by
    have e : ∑ k, C j k • a k = b j - a j := he j
    simp only [U,Matrix.add_apply,add_smul,sum_add_distrib,e]
    simp [Matrix.one_apply,ite_smul]
  have hmat : E.change = U * D.change := by
    ext j i
    apply sub_eq_zero.mp
    apply Fintype.linearIndependent_iff.mp D.independent
      (fun t => E.change j t - (U * D.change) j t) _ i
    simp_rw [sub_smul,sum_sub_distrib,← E.coordinates,hb,D.coordinates,Finset.smul_sum,
      smul_smul,Matrix.mul_apply,Finset.sum_smul]
    exact sub_eq_zero.mpr (Finset.sum_comm)
  have hm : E.change.submatrix id D.reindex = U * D.change.submatrix id D.reindex := by
    rw [hmat]
    ext i j
    simp [Matrix.mul_apply]
  have hv : (E.change.submatrix id D.reindex).det = D.determinant := by
    rw [hm,Matrix.det_mul,hd,one_mul]
    rfl
  let E' : RowBasis K old b :=
    ⟨D.reindex,E.change,E.independent,E.coordinates,hv.symm ▸ D.determinant_ne⟩
  have hdet : E'.determinant = D.determinant := hv
  rw [← hdet]
  exact E'.determinant_norm E τ rfl rfl

variable [NumberField K] {P S : Type} [Fintype P] [Fintype S] {n : ℕ}
  {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  (r t : RowSystem K P S n q f) (p : Coord n S → ℕ)
  (ho : r.packetRows = t.packetRows)
  (h : ∀ g u, 0 < u → ∀ k : ℕ, 0 < k → ∀ i, k ≤ finalOrders f n g u i →
    t.finalRows g u i - r.finalRows g u i ∈ span K
      {x | ∃ j, k ≤ finalOrders f n g u j ∧ p j < p i ∧ r.finalRows g u j = x})

include ho h in
theorem flag_slot_log (g : Aut K) (u : ℝ) (hu : 0 < u) :
    r.slotLog g u = t.slotLog g u := by
  unfold RowSystem.slotLog
  apply sum_congr rfl
  intro k _
  have hk := Nat.succ_pos k
  simp only [RowSystem.avgLog,RowSystem.levelDet,dite_eq_left hu,dite_eq_left hk]
  apply congrArg (· / (Module.finrank ℚ K : ℝ))
  apply sum_congr rfl
  intro τ _
  apply congrArg Real.log
  apply lift_det_norm (r.basis g u hu (k+1) hk) (t.basis g u hu (k+1) hk) τ
    (by rw [ho]) (fun i => p i.val)
  intro i
  apply span_mono _ (h g u hu (k+1) hk i.val i.property)
  rintro _ ⟨j,hj,hp,rfl⟩
  exact ⟨⟨j,hj⟩,hp,rfl⟩

include ho h in
theorem flag_logdet : r.logdet = t.logdet := by
  unfold RowSystem.logdet
  apply sum_congr rfl
  intro g _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact congrArg (· / u^2) (flag_slot_log r t p ho h g u hu)

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.earlier_sum
#print axioms Global366.SlotEnergy.Component.flag_unit_det
#print axioms Global366.SlotEnergy.Component.lift_det_norm
#print axioms Global366.SlotEnergy.Component.flag_slot_log
#print axioms Global366.SlotEnergy.Component.flag_logdet
