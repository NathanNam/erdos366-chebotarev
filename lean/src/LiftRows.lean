import FilteredLift

/-! Produce the project's actual change matrices from the filtered basis
criterion. No determinant size estimate is used or claimed. -/
namespace Global366.SlotEnergy.Component
open Submodule Set GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {K V W I L P : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I] [Fintype L] [Fintype P]

theorem row_basis {old : P → V} {new : I → V}
    (ha : LinearIndependent K old) (hb : LinearIndependent K new)
    (hs : span K (range old) = span K (range new)) :
    Nonempty (RowBasis K old new) := by
  classical
  have hc : Fintype.card I = Fintype.card P := by
    rw [← finrank_span_eq_card ha, ← finrank_span_eq_card hb,hs]
  let e := Fintype.equivOfCardEq hc
  have h (i : I) : ∃ c : P → K, (∑ j, c j • old j) = new i := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hs]
    exact subset_span ⟨i,rfl⟩
  choose c he using h
  let C : Matrix I P K := Matrix.of c
  refine ⟨⟨e,C,ha,fun i => (he i).symm,?_⟩⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  have hz (p : P) : (∑ i, f i * c i p) = 0 := by
    obtain ⟨j,rfl⟩ := e.surjective p
    have hv := congrFun hf j
    simpa [C, Matrix.row, Matrix.submatrix_apply, Finset.sum_apply] using hv
  apply Fintype.linearIndependent_iff.mp hb f
  simp_rw [← he, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,hz,zero_smul,Finset.sum_const_zero]

theorem lift_basis (old : P → V) (p : P → ℕ) (q : V →ₗ[K] W)
    (a : L → V) (b : I → W) (s : L → ℕ) (r : I → ℕ)
    (hr : ∀ i, 0 < r i)
    (hp : ∀ k, 0 < k → LinearIndependent K (atLevel p old k))
    (ha : ∀ k, 0 < k → LinearIndependent K (atLevel s a k))
    (hA : ∀ k, 0 < k → span K (range (atLevel s a k)) =
      span K (range (atLevel p old k)) ⊓ LinearMap.ker q)
    (hb : ∀ k, 0 < k → LinearIndependent K (atLevel r b k))
    (hB : ∀ k, 0 < k → span K (range (atLevel r b k)) =
      (span K (range (atLevel p old k))).map q) :
    ∃ v : I → V, (∀ i, v i ∈ span K (range (atLevel p old (r i))) ∧ q (v i) = b i) ∧
      ∀ k, 0 < k → Nonempty (RowBasis K (atLevel p old k)
        (Sum.elim (atLevel s a k) (atLevel r v k))) := by
  let U (k : ℕ) := span K (range (atLevel p old k))
  have hU : Antitone U := by
    intro m n hmn
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val,hmn.trans i.property⟩,rfl⟩
  obtain ⟨v,hv,hl⟩ := lift_all_levels U hU q a b s r hr ha hA hb hB
  exact ⟨v,hv,fun k hk => row_basis (hp k hk) (hl k hk).1 (hl k hk).2.symm⟩

variable [NumberField K] {S : Type} [Fintype S] {n : ℕ}
  {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
def of_levels (old : P → Coord n S → K) (new : Aut K → ℝ → Coord n S → Coord n S → K)
    (h : ∀ g u, 0 < u → ∀ k, 0 < k →
      let rows := atLevel (fun j => q j g u) old k
      let targets := atLevel (finalOrders f n g u) (new g u) k
      LinearIndependent K rows ∧ LinearIndependent K targets ∧
        span K (range rows) = span K (range targets)) :
    RowSystem K P S n q f where
  packetRows := old
  finalRows := new
  basis g u hu k hk := Classical.choice (row_basis
    (h g u hu k hk).1 (h g u hu k hk).2.1 (h g u hu k hk).2.2)

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.row_basis
#print axioms Global366.SlotEnergy.Component.lift_basis
#print axioms Global366.SlotEnergy.Component.of_levels
