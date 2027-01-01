import OrientSeparate
import OrientUnit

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

variable (T : Slots K M) (v : PPlace K p.val) {i j : Fin N}

/-- The side at the larger shift is the side at the smaller shift
multiplied by the ratio of the frequencies. -/
def allowed (T : Slots K M) (p : Nat.Primes) (i j : Fin N) (g h : Aut K) : Prop :=
  T.label h ≡ p.val^(j.val-i.val) * T.label g [MOD M]

theorem branch_root (g : Aut K) :
    atBranch v g T.root = (atPlace p v T.root) ^ T.label g := by
  change atPlace p v (g T.root) = _
  rw [T.act, map_pow]

theorem kernel_disallowed (hp : p.val ≠ M) (hij : i ≤ j) {g h : Aut K}
    (hne : ¬ allowed T p i j g h) :
    fullKernel v i j g h = 0 ∧ fullKernel v j i h g = 0 := by
  let z : 𝓞 K := ⟨T.root,T.orderM.isIntegral T.prime.pos⟩
  have hw : IsPrimitiveRoot (atPlace p v T.root) M :=
    T.orderM.map_of_injective (atPlace p v).injective
  have hm : 1 ≤ ‖atBranch v h z - atBranch v g z ^ (p.val ^ (j.val-i.val))‖ := by
    change 1 ≤ ‖atBranch v h T.root - atBranch v g T.root ^ (p.val ^ (j.val-i.val))‖
    rw [branch_root,branch_root,← pow_mul,mul_comm (T.label g)]
    exact (root_distance T.prime hp hw hne).ge
  have hr := prism_separate (Change.actual (prism p) K) i.val (j.val-i.val)
    (atBranch v g) (atBranch v h) z hm
  rw [Nat.add_sub_of_le (show i.val ≤ j.val from hij)] at hr
  unfold fullKernel fullRaw
  constructor
  · split
    · rfl
    · rw [ord,hr.2,Real.log_one,neg_zero,zero_div]
  · split
    · rfl
    · rw [ord,hr.1,Real.log_one,neg_zero,zero_div]

theorem kernel_rule (hp : p.val ≠ M) (hij : i ≤ j) {g h : Aut K}
    (hne : fullKernel v i j g h ≠ 0 ∨ fullKernel v j i h g ≠ 0) :
    T.label h ≡ p.val^(j.val-i.val) * T.label g [MOD M] := by
  by_contra he
  have hh := kernel_disallowed T v hp hij he
  exact hne.elim (fun a => a hh.1) (fun a => a hh.2)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms branch_root
#print axioms kernel_disallowed
#print axioms kernel_rule
