import FlagBuild

/-! A finite test of the common flag for fixed step order data. Free
packet rows are checked only at the first cut. All other tests use
the left endpoints, with explicit bounds on level and priority. -/
namespace Global366.SlotEnergy.Component
open GainLink.Packet Finset Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K P I S : Type} [Field K] [Fintype P] [Fintype I] [Fintype S]

def test (p : I → ℕ) (old : P → I → K) (q : P → ℕ) (b : I → I → K) (o : I → ℕ) :=
  LinearIndependent K (atLevel q old 1) ∧
  ∀ k, 0 < k → k ≤ max (univ.sup q) (univ.sup o) → ∀ t, t ≤ univ.sup p →
    Graded p (level K old q k) t = span K {v | ∃ i, k ≤ o i ∧ p i = t ∧ b i = v}

variable {p : I → ℕ} {old : P → I → K} {q : P → ℕ} {b : I → I → K} {o : I → ℕ}

theorem finite_flag (h : test p old q b o) :
    (∀ k, 0 < k → LinearIndependent K (atLevel q old k)) ∧ Adapted p old q b o := by
  constructor
  · intro k hk
    let f : {j // k ≤ q j} → {j // 1 ≤ q j} := fun j => ⟨j.val,hk.trans_le j.property⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : {j // 1 ≤ q j} => z.val) he)
    exact h.1.comp f hf
  intro k hk t
  by_cases ht : t ≤ univ.sup p
  · by_cases hh : k ≤ max (univ.sup q) (univ.sup o)
    · exact h.2 k hk hh t ht
    have hz : level K old q k = ⊥ := by
      apply eq_bot_iff.mpr
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (hh (j.property.trans ((le_sup (f:=q) (mem_univ _)).trans (le_max_left _ _)))).elim
    rw [hz,Graded,bot_inf_eq,Submodule.map_bot]
    symm
    apply eq_bot_iff.mpr
    apply span_le.mpr
    rintro _ ⟨j,hj,_,rfl⟩
    exact (hh (hj.trans ((le_sup (f:=o) (mem_univ _)).trans (le_max_right _ _)))).elim
  have hn (i : I) : p i ≠ t := fun e => ht (e ▸ le_sup (f:=p) (mem_univ i))
  have hz : piece K p t = 0 := by
    apply LinearMap.ext; intro x; funext i
    simp only [piece_apply,ite_eq_right (hn i),LinearMap.zero_apply,Pi.zero_apply]
  rw [Graded,hz,Submodule.map_zero]
  symm
  apply eq_bot_iff.mpr
  apply span_le.mpr
  rintro _ ⟨i,_,he,rfl⟩
  exact (hn i he).elim

theorem test_empty (p : I → ℕ) (old : P → I → K) (b : I → I → K) :
    test p old 0 b 0 := by
  have : IsEmpty {i : P // 1 ≤ (0:P → ℕ) i} := ⟨fun i => Nat.not_succ_le_zero 0 i.property⟩
  refine ⟨linearIndependent_empty_type,?_⟩
  intro k hk h
  have h0 : max (univ.sup (0:P → ℕ)) (univ.sup (0:I → ℕ)) ≤ 0 :=
    max_le (Finset.sup_le fun _ _ => le_rfl) (Finset.sup_le fun _ _ => le_rfl)
  exact (hk.not_ge (h.trans h0)).elim

theorem mesh_cell (D : Mesh) {u : ℝ} (hu : u ∈ Set.Ico (D.z 0) (D.z D.N)) :
    ∃ i, i < D.N ∧ u ∈ Set.Ico (D.z i) (D.z (i+1)) := by
  suffices aux : ∀ n ≤ D.N, u < D.z n →
      ∃ i, i < D.N ∧ u ∈ Set.Ico (D.z i) (D.z (i+1)) from aux D.N le_rfl hu.2
  intro n
  induction n with
  | zero => exact fun _ h => False.elim ((not_lt.mpr hu.1) h)
  | succ n ih =>
    intro hn h
    by_cases ht : u < D.z n
    · exact ih (by omega) ht
    · exact ⟨n,hn,le_of_not_gt ht,h⟩

variable [NumberField K] {n : ℕ} {x y c d : K}
  {a : P → Profile (Aut K)} {f : S → Profile (Aut K)}

def from_cells (D : Mesh) (A : P → Coord n S → K) (r : Option S → ℕ)
    (hr : Function.Injective r) (hd : x*d-y*c = 1) (ha : ∀ j, D.Step (a j))
    (hf : ∀ i, D.Step (fun g u => finalOrders f n g u i))
    (h : ∀ g m, m < D.N → test (priorities n r) A (fun j => a j g (D.z m))
      (monomials S n x y c d g).row (finalOrders f n g (D.z m))) :
    Plan x y n a f := by
  have ht (g : Aut K) (u : ℝ) (hu : 0 < u) :
      test (priorities n r) A (fun j => a j g u)
        (monomials S n x y c d g).row (finalOrders f n g u) := by
    by_cases hm : u ∈ Set.Ico (D.z 0) (D.z D.N)
    · obtain ⟨m,he,hm'⟩ := mesh_cell D hm
      have eq : (fun j => a j g u) = (fun j => a j g (D.z m)) :=
        funext fun j => (ha j).on_cell g m he u hm'
      have et : finalOrders f n g u = finalOrders f n g (D.z m) :=
        funext fun i => (hf i).on_cell g m he u hm'
      rw [eq,et]
      exact h g m he
    have eq : (fun j => a j g u) = 0 := funext fun j => (ha j).off_grid g u hu hm
    have et : finalOrders f n g u = 0 := funext fun i => (hf i).off_grid g u hu hm
    rw [eq,et]
    exact test_empty _ _ _
  exact ⟨A,r,hr,c,d,hd,fun g u hu => (finite_flag (ht g u hu)).1,
    fun g u hu => (finite_flag (ht g u hu)).2⟩

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.finite_flag
#print axioms Global366.SlotEnergy.Component.test_empty
#print axioms Global366.SlotEnergy.Component.from_cells
