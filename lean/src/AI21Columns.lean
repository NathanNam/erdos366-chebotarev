import AI21Empty
import AI21Axes
import AH21Graph
import T18Real

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift
variable {p : Nat.Primes} {E ι : Type} [Field E] {m k : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ) (F : Coordinates p E k)
  (c : ι → Fin k → E) (z : ι → Fin m → E)
  [Fintype ι]

def body : Independent τ c → Block p E :=
  fun h => ⟨ι, inferInstance, k, τ, q, F, c, h⟩

def liveIndex (ι : Type) : ι ≃ Empty ⊕ ι where
  toFun := Sum.inr
  invFun := Sum.elim Empty.elim id
  left_inv _ := rfl
  right_inv
    | .inl x => nomatch x
    | .inr _ => rfl

omit [Field E] [Fintype ι] in
theorem row_append :
    together (layout m k) z c = fun i => Fin.append (z i) (c i) :=
  funext fun _ => join_append _ _

variable [NumberField E] [IsGalois ℚ E]

theorem actual_cost (w : Fin (m+k) → ℝ) (u : ℝ) (h : Independent τ c) :
    signedCost τ q (diagonal (LinearEquiv.refl _ (Col ((prism p).R E) m)) F)
      (together (layout m k) z c) (fun j => u*w j) =
      localValue (extend (silent p E m) (body τ q F c h) z) w u := by
  rw [row_append]
  let X := extend (silent p E m) (body τ q F c h) z
  let := X.fin
  exact Transport.signed_reindex (liveIndex ι) X.τ X.q X.F X.rows X.free (fun j => u*w j)

end
end Erdos366.HeadBlock
