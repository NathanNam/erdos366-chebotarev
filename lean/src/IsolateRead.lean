import IsolateFour

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open LiftChain SymStep
variable {I J : Type} [Fintype I] [Fintype J] (x y c d : K) (g : Aut K) (τ : K →ₐ[ℚ] ℂ)

theorem read_scalar (r : Coord n J → ℂ) (j : J) :
    observe x y c d g τ r (.inr j) = r (.inr j) := by
  simp [observe,Fintype.sum_sum_type,monomials,Matrix.one_apply,tariff]

theorem read_symmetric (r : Coord n J → ℂ) (t : Fin (n+1)) :
    observe x y c d g τ r (.inl t) =
      (∑ i : Fin (n+1), r (.inl i) * τ
        (powerMatrix n (g.symm d) (g.symm (-y)) (g.symm (-c)) (g.symm x) i t)) *
          (Real.exp (gs n (archLog (g.symm x) (g.symm y) τ) t.val) : ℂ) := by
  simp [observe,Fintype.sum_sum_type,monomials,tariff]

theorem read_expand (k : ℕ) (R : I → Coord n J → ℂ) (i : Incoming I J k)
    (a : Coord n (Remaining I J k)) :
    observe x y c d g τ (expand k R i) a =
      expand k (fun l => observe x y c d g τ (R l)) i a := by
  rcases i with ⟨l,_|⟨b,_|t⟩⟩|⟨j,t⟩ <;> rcases a with v|⟨q,s⟩
  · change _ = observe x y c d g τ (R l) (.inl v)
    rw [read_symmetric,read_symmetric]
    rfl
  · cases q <;> simp only [read_scalar,expand,LiftChain.seed]
  all_goals simp [read_scalar,read_symmetric,expand,LiftChain.feed,LiftChain.fresh]

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.read_scalar
#print axioms Census.read_symmetric
#print axioms Census.read_expand
