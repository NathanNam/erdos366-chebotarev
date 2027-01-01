import R59Convert
import R59Select
import R59Increment
namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}

variable [Fintype D] [Fintype X] [Fintype Y] {S : D → X → K} {T : D → Y → K}
variable {M : X × Y → K} {u : D → X}

omit [Fintype X] in
theorem recorded_ne (g : D → ∀ i, Z i) (B : I → Finset Plane)
    (hs : separated S) (hh : (wordsOf h).Nonempty) :
    slice read k h (attach g B S) ≠ 0 := by
  obtain ⟨w,hw⟩ := hh
  choose x hx using fun d => Function.ne_iff.mp (hs.1 d)
  let y : Fin k → Ambient D X Z B := fun j => ((w j,x (w j)),fun i _ => g (w j) i)
  have hc : hist (read ∘ y) = h := (Finset.mem_filter.mp hw).2
  refine Function.ne_iff.mpr ⟨y,?_⟩
  rw [slice,ite_eq_left hc,tpow_apply,Pi.zero_apply]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => by simpa [attach,y] using hx (w j)

variable [Fintype I] [∀ i, Fintype (Z i)]

theorem per_copy (P : PlanePrice v) (a : Plane) (L : Layout Plane X) (N : Layout Plane Y)
    (g : D → ∀ i, Z i) (B : I → Finset Plane)
    (hm : Body.Selects u S T M) (ht : separated T) (hk : 0 < k)
    (hh : (wordsOf h).Nonempty) :
    restricted P a N g B T h ≤ restricted P a L g B S h + P.real (L.prod N) M := by
  have hq := (convert_word P a L N g B hm h).trans
    (add_le_add (P.val_le_real _ _) (nsmul_le_nsmul_right (P.val_le_real _ _) k))
  rw [P.val_eq_real _ (recorded_ne g B ht hh),← WithBot.coe_nsmul,← WithBot.coe_add,
    WithBot.coe_le_coe,nsmul_eq_mul] at hq
  unfold restricted
  rw [div_le_iff₀' (Nat.cast_pos.mpr hk),mul_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr hk).ne']
  exact hq

end
end Erdos366.Rear
