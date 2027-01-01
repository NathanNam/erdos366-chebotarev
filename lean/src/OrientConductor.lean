import OrientSaturate
import OrientDiff

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

/-- Off the distinguished side the equal-shift mass is exactly that
of a full nontrivial tame cyclotomic step. No inertia assumption. -/
theorem diagonal_other (T : Slots K p.val) (v : PPlace K p.val) (i : Fin N)
    (g : Aut K) (a : ℕ) (ha : 0 < a) (hb : a < p.val) (hne : T.label g ≠ a) :
    (∑ t ∈ univ.filter (fun t => T.label t = a), fullKernel v i i g t) =
      1/((p.val:ℝ)-1) := by
  let P := Change.actual (prism p) K
  let z : 𝓞 K := ⟨T.root,T.orderM.isIntegral p.prop.pos⟩
  let x := (atPlace p v T.root)^a
  let y := P.of z - P.teich i.val x
  let S := univ.filter (fun t => T.label t = a)
  have hx : x^p.val = 1 := by
    have ht : IsPrimitiveRoot (atPlace p v T.root) p.val := T.orderM.map_of_injective (atPlace p v).injective
    dsimp [x]
    rw [pow_right_comm,ht.pow_eq_one,one_pow]
  have hxn : ‖x‖ ≤ 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p.val,p.prop.pos,hx⟩).norm_eq_one.le
  have he (t : Aut K) : P.ev (i.val,atBranch v t) y = atBranch v t T.root - x := by
    dsimp [y]
    rw [map_sub,P.ev_of,P.ev_teich _ _ _ hxn]
    rfl
  have hlt : i.castSucc < i.succ := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have hh := saturated_test v hlt S g (fun h => hne (mem_filter.mp h).2) y (by
    intro t ht
    change P.ev (i.val,atBranch v t) y = 0
    rw [he,branch_root,(mem_filter.mp ht).2]
    exact sub_self _) (by
    intro h
    have ht := P.teich_consistent (P.isTeich_teich i.val x) i.val 1
      (atBranch v h) (atBranch v h)
    rw [P.ev_teich _ _ _ hxn,pow_one,hx] at ht
    have htop : P.ev (i.succ.val,atBranch v h) y = atBranch v h T.root - 1 := by
      dsimp [y]
      rw [map_sub,P.ev_of,ht]
      rfl
    have hw := T.orderM.map_of_injective (atBranch v h).injective
    rw [htop]
    exact ⟨sub_ne_zero.mpr (hw.ne_one p.prop.one_lt),
      (root_exact_order hw).trans (special_side_mass T v hlt h a ha hb).symm⟩)
  have hc (t : Aut K) : fullKernel v i i g t = fullKernel v i.castSucc i.castSucc g t := by
    unfold fullKernel
    rw [raw_order,raw_order]
    rfl
  simp only [hc]
  exact hh.trans ((congrArg (ord p) (he g)).trans (side_distance T v g a ha hb hne).2)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms diagonal_other
