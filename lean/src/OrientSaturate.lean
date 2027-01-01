import OrientDivision
import OrientTransportUnit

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

/-- Equality of the higher-shift test bounds implies equality at
the originating shift wherever the test does not vanish. -/
theorem saturated_test (v : PPlace K p.val) {i j : Fin N} (hij : i < j)
    (S : Finset (Aut K)) (g : Aut K) (hg : g ∉ S) :
    let P := Change.actual (prism p) K
    ∀ y : P.R, (∀ t ∈ S, P.ev (i.val,atBranch v t) y = 0) →
      (∀ h : Aut K, P.ev (j.val,atBranch v h) y ≠ 0 ∧
        ord p (P.ev (j.val,atBranch v h) y) = ∑ t ∈ S, fullKernel v j i h t) →
      (∑ t ∈ S, fullKernel v i i g t) = ord p (P.ev (i.val,atBranch v g) y) := by
  intro P y hy hu
  obtain ⟨c,hc⟩ := Change.joint_zero P i.val (S.map (atBranch v).toEmbedding) y (by
    intro τ ht
    obtain ⟨t,hm,rfl⟩ := mem_map.mp ht
    exact hy t hm)
  rw [prod_map] at hc
  have htop (h : Aut K) : ‖P.ev (j.val,atBranch v h) c‖ = 1 := by
    have ht := hu h
    rw [hc,map_mul] at ht
    apply unit_of_same_order _ _ ht.1
    exact ht.2.trans (branch_sum_order v i j h S (fun _ _ hn =>
      hij.ne' (Fin.ext (congrArg Prod.fst hn)))).symm
  have hb := lower_unit v hij g c htop
  have hx := branch_sum_order v i i g S (fun t ht he =>
    hg (((atBranch v).injective (congrArg Prod.snd he)).symm ▸ ht))
  rw [← hx,hc,map_mul,ord,ord,norm_mul,hb,mul_one]
  rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms saturated_test
