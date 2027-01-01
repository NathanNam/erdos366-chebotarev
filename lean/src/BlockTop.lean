import BlockEnd

/-! A necessary test at a single interior slot. The last monomial
line distinguishes projectively different labels in every positive
degree. Scalar orders and the companion play no role. -/
namespace Global366.SlotEnergy.Component.SymBlock
open SymStep GainLink.Packet Matrix Submodule Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000

variable {K S : Type} [Field K] [NumberField K] [Fintype S] {n : ℕ} {x y c d : K}

def peak (n : ℕ) := Global366.Orders.offset n 2 (Trace.cut 192 2).toNat + 2*n

theorem peak_pos (hn : 0 < n) : 0 < peak n := by unfold peak; omega

def lastRow (S : Type) (n : ℕ) (x y c d : K) (g : Aut K) :=
  (monomials S n x y c d g).row (.inl (Fin.last n))

def topSpace (r : Option S → ℕ) (x y c d : K) (g : Aut K) (o : Coord n S → ℕ) :=
  span K {v | ∃ i, peak n ≤ o i ∧ priorities n r i = r none ∧
    (monomials S n x y c d g).row i = v}

omit [Fintype S] in
theorem top_line {r : Option S → ℕ} (hr : Function.Injective r)
    (x y c d : K) (g : Aut K) (f : S → Profile (Aut K)) (n : ℕ) :
    topSpace r x y c d g (finalOrders f n g 2) =
      span K {lastRow S n x y c d g} := by
  have h (i : Fin (n+1)) :
      peak n ≤ finalOrders f n g 2 (.inl i) ↔ i = Fin.last n := by
    change peak n ≤ Global366.Orders.order n (orderAt (1/2)) (Trace.cut 192 2).toNat i.val ↔ _
    rw [show orderAt (1/2) = 2 by norm_num [orderAt]]
    simp only [Global366.Orders.order,peak,Fin.ext_iff,Fin.val_last]
    omega
  unfold topSpace
  apply congrArg (span K)
  ext v
  constructor
  · rintro ⟨i,hi,hb,rfl⟩
    have he : block i = none := hr hb
    cases i with
    | inr s => cases he
    | inl j =>
      rw [(h j).mp hi]
      rfl
  · rintro (rfl : v = lastRow S n x y c d g)
    exact ⟨.inl (Fin.last n),(h _).mpr rfl,rfl,rfl⟩

omit [NumberField K] in
theorem corner (n : ℕ) (a b c d : K) :
    powerMatrix n a b c d (Fin.last n) 0 = b^n := by
  simp only [powerMatrix,Matrix.of_apply,Fin.val_last,Fin.val_zero,entry,tsub_self,
    zero_add,Finset.sum_range_one,add_zero]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]

theorem read_last (S : Type) [Fintype S] (n : ℕ) (x y c d : K) (g h : Aut K) :
    readAt (S:=S) (n:=n) x y c d h (.inl 0) (lastRow S n x y c d g) =
      (g.symm y*h.symm x - g.symm x*h.symm y)^n := by
  change (monomials S n x y c d g * monomials S n d (-y) (-c) x h)
    (.inl (Fin.last n)) (.inl 0) = _
  unfold monomials
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_apply₁₁,Matrix.zero_mul,add_zero,
    powerMatrix_mul,corner,map_neg]
  ring

theorem same_line (S : Type) [Fintype S] (hn : 0 < n) (g h : Aut K)
    (he : span K {lastRow S n x y c d g} ≤ span K {lastRow S n x y c d h}) :
    g.symm x*h.symm y = g.symm y*h.symm x := by
  have hm : lastRow S n x y c d g ∈ span K {lastRow S n x y c d h} := by
    apply he
    exact subset_span (Set.mem_singleton _)
  obtain ⟨z,hz⟩ := mem_span_singleton.mp hm
  have hh := congrArg (readAt (S:=S) (n:=n) x y c d h (.inl 0)) hz
  rw [map_smul,read_last,read_last,mul_comm (h.symm y),sub_self,zero_pow hn.ne',
    smul_zero] at hh
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh.symm)).symm

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms top_line
#print axioms read_last
#print axioms same_line
