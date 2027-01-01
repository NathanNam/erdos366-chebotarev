import OrientDiagonalNorm

/-! The pointwise equal-shift kernel is independent of shift, symmetric and computable from any integral element attaining the maximal difference. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {N : ℕ} {i j : Fin N}

variable (v : PPlace K p.val)

theorem diagonal_symmetry (i j : Fin N) (g h : Aut K) :
    fullKernel v i i g h = fullKernel v j j h g := by
  let F := prism p
  let P := Change.actual F K
  let a := atBranch v g
  let b := atBranch v h
  have aux (s t : ℕ) (c d : Fontaine.Branch p K) :
      ‖P.ev (s,c) (P.eta (s,d))‖ ≤ ‖P.ev (t,d) (P.eta (t,c))‖ := by
    apply (diagonal_iff F s c d (norm_nonneg _)).mpr
    intro x
    rw [norm_sub_rev]
    exact diff_le_eta P t d c x
  have hn := le_antisymm (aux i.val j.val a b) (aux j.val i.val b a)
  unfold fullKernel
  rw [raw_order,raw_order,ord,ord]
  exact congrArg (fun r => -Real.log r / Real.log p.val) hn

theorem diagonal_value (i : Fin N) (g h : Aut K) (z : 𝓞 K)
    (hz : ∀ x : 𝓞 K, ‖atBranch v g x - atBranch v h x‖ ≤
        ‖atBranch v g z - atBranch v h z‖) :
    fullKernel v i i g h = ord p (atBranch v g z - atBranch v h z) := by
  let P := Change.actual (prism p) K
  have hn := le_antisymm
    ((diagonal_iff (prism p) i.val (atBranch v g) (atBranch v h) (norm_nonneg _)).mpr hz)
    (diff_le_eta P i.val (atBranch v g) (atBranch v h) z)
  unfold fullKernel
  rw [raw_order,ord,ord,hn]

theorem diagonal_separate (i : Fin N) (g h : Aut K)
    (hz : ∃ z : 𝓞 K, ‖atBranch v g z - atBranch v h z‖ = 1) :
    fullKernel v i i g h = 0 := by
  let P := Change.actual (prism p) K
  obtain ⟨z,hz⟩ := hz
  have hn := diff_le_eta P i.val (atBranch v g) (atBranch v h) z
  rw [hz] at hn
  have hh := le_antisymm (P.norm_ev_le_one _ _) hn
  unfold fullKernel
  rw [raw_order,ord,hh,Real.log_one,neg_zero,zero_div]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms diagonal_symmetry
#print axioms diagonal_value
#print axioms diagonal_separate
