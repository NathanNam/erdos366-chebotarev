import R18Blocks

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {E : Type} [Field E] {m : ℕ}

def silent (p : Nat.Primes) (E : Type) [Field E] (m : ℕ) : Block p E :=
  ⟨Empty, inferInstance, m, Empty.elim, Empty.elim, LinearEquiv.refl _ _,
      Empty.elim, fun i => nomatch i⟩

theorem silent_weight : weight (silent p E m) = 0 := by
  unfold weight silent orderSum
  exact Finset.sum_eq_zero fun i _ => nomatch i

variable [NumberField E] [IsGalois ℚ E]

theorem empty_value (τ : Empty → Layer.Slot p E) (q : Empty → ℕ)
    (F : Coordinates p E m) (b : Empty → Fin m → E) :
    signedCost τ q F b = fun _ => 0 := by
  symm
  apply signed_unique τ q F b (fun i => nomatch i)
  · intro u _
    have hq : q = 0 := funext fun i => nomatch i
    rw [hq,Erdos366.Flag.volume,Erdos366.Flag.adjusted,Finset.sum_eq_zero (fun i _ => nomatch i),sub_zero,colength,
      measured _ _ 0 0 (initial _ _),zero_mul]
  · exact monotone_const
  · intro d s
    unfold orderSum
    rw [Finset.sum_eq_zero (fun i _ => nomatch i),zero_mul,add_zero]

theorem silent_value (w : Fin m → ℝ) (u : ℝ) :
    localValue (silent p E m) w u = 0 := by
  unfold localValue silent
  exact congrFun (empty_value (p := p) (E := E) _ _ _ _) _

end
end Erdos366.HeadBlock
