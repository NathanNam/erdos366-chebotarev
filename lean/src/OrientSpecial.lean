import OrientSpecialNorm
import OrientSpecialTest

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    {N : ℕ} {i j : Fin N}

/-- For M = p all low branches on the same side give a single test.
At the high shift its Teichmüller value is 1. -/
theorem special_side_upper (T : Slots K p.val) (v : PPlace K p.val) (hij : i < j)
    (h : Aut K) (a : ℕ) :
    (∑ g ∈ univ.filter (fun g => T.label g = a), fullKernel v j i h g) ≤
      1 / ((p.val:ℝ)-1) := by
  let P := Change.actual (prism p) K
  let z : 𝓞 K := ⟨T.root,T.orderM.isIntegral p.prop.pos⟩
  let x := (atPlace p v T.root)^a
  let y := P.of z - P.teich i.val x
  have hx : x^p.val = 1 := by
    have ht : IsPrimitiveRoot (atPlace p v T.root) p.val := T.orderM.map_of_injective (atPlace p v).injective
    dsimp [x]
    rw [pow_right_comm,ht.pow_eq_one,one_pow]
  have hxn : ‖x‖ ≤ 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p.val,p.prop.pos,hx⟩).norm_eq_one.le
  have hy (g : Aut K) (hg : g ∈ univ.filter (fun g => T.label g = a)) :
      P.ev (i.val, atBranch v g) y = 0 := by
    dsimp [y]
    rw [map_sub,P.ev_of,P.ev_teich _ _ _ hxn]
    change atBranch v g T.root - x = 0
    rw [branch_root,(mem_filter.mp hg).2]
    exact sub_self _
  have hj := Fin.lt_def.mp hij
  have he : P.ev (j.val,atBranch v h) y = atBranch v h T.root - 1 := by
    have ht := P.teich_consistent (P.isTeich_teich i.val x) i.val (j.val-i.val)
      (atBranch v h) (atBranch v h)
    rw [Nat.add_sub_of_le hj.le, P.ev_teich _ _ _ hxn] at ht
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hj).ne'
    rw [hd,pow_succ',pow_mul,hx,one_pow] at ht
    dsimp [y]
    rw [map_sub,P.ev_of,ht]
    rfl
  have hw := T.orderM.map_of_injective (atBranch v h).injective
  have hn : P.ev (j.val,atBranch v h) y ≠ 0 := by
    rw [he]; exact sub_ne_zero.mpr (hw.ne_one p.prop.one_lt)
  have hb := joint_test_bound P v hij h _ y hy hn
  rw [he] at hb
  exact hb.trans (special_root_bound hw)

/-- Since the p−1 upper bounds sum to the full row mass, all are exact. -/
theorem special_side_mass (T : Slots K p.val) (v : PPlace K p.val) (hij : i < j)
    (h : Aut K) (a : ℕ) (ha : 0 < a) (hb : a < p.val) :
    (∑ g ∈ univ.filter (fun g => T.label g = a), fullKernel v j i h g) =
      1 / ((p.val:ℝ)-1) := by
  let F (b : ℕ) := ∑ g ∈ univ.filter (fun g => T.label g = b), fullKernel v j i h g
  have hl (g : Aut K) : T.label g ∈ Ico 1 p.val := mem_Ico.mpr ⟨T.pos g,T.lt g⟩
  have hf : ∑ b ∈ Ico 1 p.val, F b = 1 := by
    simp only [F,sum_filter]
    rw [sum_comm]
    simpa [hl] using high_mass v hij h
  have hc : ∑ _b ∈ Ico 1 p.val, (1 / ((p.val:ℝ)-1)) = 1 := by
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub p.prop.one_lt.le,Nat.cast_one,
        one_div,mul_inv_cancel₀ (sub_pos.mpr (Read366.pgt p)).ne']
  have hu (b : ℕ) (_ : b ∈ Ico 1 p.val) : F b ≤ 1 / ((p.val:ℝ)-1) :=
    special_side_upper T v hij h b
  by_contra hne
  have hlt := Finset.sum_lt_sum hu ⟨a,mem_Ico.mpr ⟨ha,hb⟩,
    lt_of_le_of_ne (special_side_upper T v hij h a) hne⟩
  rw [hf,hc] at hlt
  exact lt_irrefl _ hlt

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms special_side_upper
#print axioms special_side_mass
