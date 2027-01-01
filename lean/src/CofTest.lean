import CofLower
import CofBatch

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}

/-- For each test tuple there are arbitrarily large common even degrees with
actual records realizing the target. The witnesses may depend on the tests. -/
def Meets (S : Finset Nat.Primes) (Z : F) (U : Idx → F) (ε τ : ℝ) : Prop :=
  ∀ V, allowed S Z U V → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ Even n ∧
    ∃ v, Batch Z U V n ε v ∧ meanDeficit Z U V v ≤ τ

/-- One root list and arbitrarily large auxiliary primes. One common field
per prime with a joint average estimate at the actual 24 marks. -/
def CofinalBound (a b : ℕ) (ε τ : ℝ) : Prop :=
  ∃ R, RootList a b R ∧ ∀ m : ℕ, ∃ M : ℕ, m ≤ M ∧ M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a b) M R f z u ∧
    Meets (support a b) z u ε τ

theorem of_length (hc : LengthComparison) (ha : 36 ≤ a) (b : ℕ) (he : 0 < ε) (ht : 0 ≤ τ) :
    CofinalBound a b ε τ := by
  obtain ⟨R,hr⟩ := root_list ha b
  obtain ⟨m₀,hcst⟩ := large_costs hr he
  refine ⟨R,hr,?_⟩
  intro m
  obtain ⟨M,hM,hp⟩ := Nat.exists_infinite_primes (max m₀ m)
  obtain ⟨E,ff,nf,gf,f,z,u,hl⟩ := common_lifts hr hp
  obtain ⟨n₀,hn⟩ := hcst M (le_trans (le_max_left _ _) hM) hp E f z u hl
  refine ⟨M,le_trans (le_max_right _ _) hM,hp,E,ff,nf,gf,f,z,u,hl,?_⟩
  intro V hv N
  let n := (N+n₀+1)+(N+n₀+1)
  have ep : Even n := ⟨_,rfl⟩
  have pos : 0 < n := by unfold n; omega
  obtain ⟨v,hv'⟩ := batch_exists hv (hn n (by unfold n; omega) pos ep)
  exact ⟨n,by unfold n; omega,pos,ep,v,hv',
    (batch_nonpos hc (cover_imaginary (lifts_zeta hl)) (nr_lifts hr hl) hv pos ep hv').trans ht⟩

#check of_length

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms Meets
#print axioms CofinalBound
#print axioms of_length
