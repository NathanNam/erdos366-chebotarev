import AJ21Rows
import AI21Peel

namespace Erdos366.TwoBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock
variable {p : Nat.Primes} {E ι : Type} [Field E] {m n : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ)
  (r : ι → Bool) (c : ι → Fin (m+n) → E)
  [Fintype ι] [NumberField E] [IsGalois ℚ E] (F : Coordinates p E m) (G : Coordinates p E n)
  (w : Fin m → ℝ) (v : Fin n → ℝ)

def earlierBlock (h : Ordered τ r c) :=
  body (τ ∘ Subtype.val) (q ∘ Subtype.val) F (front r c) h.2.1

def laterBlock (h : Ordered τ r c) :=
  body (τ ∘ Subtype.val) (q ∘ Subtype.val) G (back r c) h.2.2

def depths (a b : ℝ) := Fin.append (fun i => a+w i) (fun j => b+v j)

theorem combine (h : Ordered τ r c) (hc : Independent τ c)
    (d : Fin (m+n) → ℝ) (u : ℝ) :
    signedCost τ q (diagonal F G) c (fun j => u*d j) =
      localValue (extend (earlierBlock τ q r c F h) (laterBlock τ q r c G h) (prior r c)) d u := by
  have he := Transport.signed_reindex (pick r) τ q (diagonal F G) c hc (fun j => u*d j)
  rw [picked_index,picked_index,picked_rows τ r c h] at he
  exact he.symm

def hurdle (h : Ordered τ r c) :=
  depthCost (earlierBlock τ q r c F h) (laterBlock τ q r c G h) (prior r c)

def limit (h : Ordered τ r c) :=
  max 0 (hurdle τ q r c F G h) + ‖w‖ + ‖v‖

theorem gap_at (h : Ordered τ r c) (a b u : ℝ) (hu : 1 ≤ u)
    (hg : limit τ q r c F G w v h ≤ a-b) (i : Fin m) (j : Fin n) :
    hurdle τ q r c F G h + u * (b+v j) ≤ u * (a+w i) := by
  have hi := norm_le_pi_norm w i
  have hj := norm_le_pi_norm v j
  rw [Real.norm_eq_abs] at hi hj
  unfold limit at hg
  have hi' := (neg_le_abs _).trans hi
  have hj' := (le_abs_self _).trans hj
  have hk : max 0 (hurdle τ q r c F G h) ≤ (a+w i)-(b+v j) := by linarith
  exact mul_gap hu (sub_nonneg.mp ((le_max_left _ _).trans hk)) ((le_max_right _ _).trans hk)

end
end Erdos366.TwoBlocks
