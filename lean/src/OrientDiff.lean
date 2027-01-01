import OrientDiagonalRoot
import OrientRule

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

/-- Distinct sides are represented by p-th roots whose ratio is primitive. -/
theorem side_distance (T : Slots K p.val) (v : PPlace K p.val) (g : Aut K) (a : ℕ)
    (ha : 0 < a) (hb : a < p.val) (hne : T.label g ≠ a) :
    atBranch v g T.root - (atPlace p v T.root)^a ≠ 0 ∧
    ord p (atBranch v g T.root - (atPlace p v T.root)^a) = 1 / ((p.val:ℝ)-1) := by
  rw [branch_root]
  let w := atPlace p v T.root
  have hw : IsPrimitiveRoot w p.val := T.orderM.map_of_injective (atPlace p v).injective
  have hf : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨p.val,p.prop.pos,hw.pow_eq_one⟩
  have hc : a.Coprime p.val :=
    (p.prop.coprime_iff_not_dvd.mpr (fun h => hb.not_ge (Nat.le_of_dvd ha h))).symm
  have hu := hw.pow_of_coprime a hc
  have hn := hu.ne_zero p.prop.ne_zero
  have he : w^(T.label g) ≠ w^a := by
    intro e
    apply hne
    have hm := hf.pow_eq_pow_iff_modEq.mp e
    rw [← hw.eq_orderOf] at hm
    exact hm.eq_of_lt_of_lt (T.lt _) hb
  have hq : IsPrimitiveRoot (w^(T.label g) / w^a) p.val := by
    refine isPrimitiveRoot_of_mem_nthRootsFinset p.prop ?_ (fun e => he ((div_eq_one_iff_eq hn).mp e))
    rw [Polynomial.mem_nthRootsFinset p.prop.pos,div_pow,hu.pow_eq_one,
        pow_right_comm w (T.label g),hw.pow_eq_one,one_pow,div_one]
  refine ⟨sub_ne_zero.mpr he,?_⟩
  have hh := root_exact_order hq
  rw [ord,div_sub_one hn,norm_div,norm_pow,hf.norm_eq_one,one_pow,div_one] at hh
  exact hh

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms side_distance
