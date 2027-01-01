import AO76Setup

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

open Erdos366.Carry Erdos366.CarryCut
variable {X ι : Type} {r : ℕ} {I J K : Sector} {P : Plane} {d H s : ℝ}
variable [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {L : PriceModel} {A : Env X} {b : Body L X} {x : X → ι → ℤ} {Y S : ℝ}

def errorBound (k : ℕ) (s H S : ℝ) := 4*k*(s*H)*S*Real.exp (-S)

theorem net_cost (h : I.Bisect J K) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hs : 0 ≤ s) (hS : 1 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (hw : Real.log (modulus r) * (K.w ({0} ∪ {P}) - K.w {0}) ≤ H*S*Real.exp (-S))
    (hb : b.Sep) (ht : A.Typed I x) (hx : Holds b (tap L 0 x))
    (hv : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) :
    let Δ := (cut b x r d P H s).cost (arena A J K (Box ι r)) - b.cost A -
      (seed L (Box ι r) (s*d)).cost (world J K (Box ι r))
    0 ≤ Δ ∧ Δ ≤ errorBound (Fintype.card ι) s H S := by
  let b₀ := attach b (reduce r ∘ x) (s*d)
  let Γ := arena A J K (Box ι r)
  have h₀ : b₀.cost Γ - b.cost A - (seed L (Box ι r) (s*d)).cost (world J K (Box ι r)) = 0 :=
    start h (mul_nonneg hs hd) hb ht hx r
  have hsep : b₀.Sep := attach_sep hb
  have hz : Holds b₀ (tap L 0 discarded) := (parts b (Box ι r)).2.right _
  have hy : Holds b₀ (tap L 0 witness) := (parts b (Box ι r)).1.right _
  obtain ⟨z₁,z₂⟩ := discard_cost hsep (z_type A J K ι r) hz (s • P) (scale_width K P hs).le
  have z₃ : (b₀ + tap L (s • P) discarded).cost Γ - b₀.cost Γ ≤
      (Fintype.card ι : ℝ)*(s*H)*S*Real.exp (-S) := by
    apply z₂.trans
    have hp := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hs)
    linarith only [hp]
  have h₂ : Real.log 2 ≤ S := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hd' := mul_nonneg hs hH
  obtain ⟨c₁,_,c₂⟩ := carry_cost x h₂ hm hv hd'
    (hsep.add_right (tap L (s • P) discarded)) h.left_le
    (old_type (J := J) (K := K) x ht r) (y_type A J K ι r)
    ((old_floor hx r (s*d)).right _) (hy.right _)
  have c₃ := c₂.trans (budget _ hd' hS)
  dsimp only [cut,errorBound]
  dsimp only [Γ,b₀] at *
  constructor
  · linarith only [h₀,z₁,c₁]
  · linarith only [h₀,z₃,c₃]

end
end Erdos366.Splice
