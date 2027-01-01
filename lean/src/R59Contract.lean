import R59Actual

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane}

variable {X Y : Type} {k : ℕ} {S : D → X → K} {T : D → Y → K}
variable {M : X × Y → K} {u : D → X}

abbrev replaceBody (y : Ambient D Y Z B) (x : X) : Ambient D X Z B :=
  ((y.1.1,x),y.2)

theorem term_conversion (g : D → ∀ i, Z i) (B : I → Finset Plane)
    (hm : Body.Selects u S T M) (y : Ambient D Y Z B) (x : X) :
    attach g B S (replaceBody y x) * M (x,y.1.2) =
      if x = u (read y) then attach g B T y else 0 := by
  simp only [attach,read]
  rw [ite_mul, zero_mul, hm y.1.1 x y.1.2]
  split_ifs <;> rfl

theorem word_conversion (g : D → ∀ i, Z i) (B : I → Finset Plane)
    (hm : Body.Selects u S T M) (h : D → Fin (k+1))
    (y : Fin k → Ambient D Y Z B) (x : Fin k → X) :
    slice read k h (attach g B S) (fun j => replaceBody (y j) (x j)) *
      tpow M k (fun j => (x j,(y j).1.2)) =
    if x = (fun j => u (read (y j))) then slice read k h (attach g B T) y else 0 := by
  have hw : read ∘ (fun j => replaceBody (y j) (x j)) = read ∘ y := rfl
  simp only [slice,hw,tpow_apply,ite_mul,zero_mul,← Finset.prod_mul_distrib]
  by_cases hx : x = (fun j => u (read (y j)))
  · rw [ite_eq_left hx]
    apply congrArg (fun s => if hist (read ∘ y) = h then s else (0:K))
    exact Finset.prod_congr rfl fun j _ => (term_conversion g B hm (y j) (x j)).trans
      (ite_eq_left (congrFun hx j))
  rw [ite_eq_right hx]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have he := (term_conversion g B hm (y j) (x j)).trans (ite_eq_right hj)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) he, ite_self]

end
end Erdos366.Rear
