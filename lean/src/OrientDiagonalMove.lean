import OrientMass

/-! Right translation of every branch evaluation follows by applying a field automorphism only to the integral basis in an arithmetic tensor expansion. This argument works at all shifts and places. -/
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

theorem branch_move (g k : Aut K) (x : 𝓞 K) :
    atBranch v g (k • x : 𝓞 K) = atBranch v (g*k) x := by
  rfl

theorem eval_move (F : Fontaine p) (k : Aut K) (x : (Change.actual F K).R) :
    ∃ y : (Change.actual F K).R, ∀ (s : ℕ) (g : Aut K),
      (Change.actual F K).ev (s,atBranch v g) y =
        (Change.actual F K).ev (s,atBranch v (g*k)) x := by
  obtain ⟨c,rfl⟩ := actual_cover F K x
  refine ⟨∑ l, (Change.actual F K).of (k • (Fontaine.arithBasis p K l)) *
    actualIncl F K (c l),?_⟩
  intro s g
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro l _
  rw [map_mul,map_mul,actual_ev,actual_ev,Prism.ev_of,Prism.ev_of]
  exact congrArg (· * F.atShift s (c l)) (branch_move v g k _)

theorem contact_move_le (F : Fontaine p) (s t : ℕ) (g h k : Aut K) :
    let P := Change.actual F K
    ‖P.ev (s,atBranch v (g*k)) (P.eta (t,atBranch v (h*k)))‖ ≤
      ‖P.ev (s,atBranch v g) (P.eta (t,atBranch v h))‖ := by
  intro P
  obtain ⟨y,hy⟩ := eval_move v F k (P.eta (t,atBranch v (h*k)))
  have hz : P.ev (t,atBranch v h) y = 0 := (hy t h).trans (P.ev_eta_self _)
  obtain ⟨r,hr⟩ := (P.ker _ _).mp hz
  rw [← hy s g,hr,map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one _ _)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms branch_move
#print axioms eval_move
#print axioms contact_move_le
