import R59Lift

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
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost NumberField
local notation "Qbar" => AlgebraicClosure ℚ

variable {ν : Type} {S : D → X → MvPolynomial ν K} {i : K →+* Qbar}
variable {L : Layout Plane X} {H : Family ν Qbar} {w : ν → ℝ}
variable {e t r C : ℝ}
open Erdos366.Prices.Cut

def bodyState (g : D → ∀ i, Z i) (B : I → Finset Plane) (p : Present K (D × X) ν) :
    Present K (Ambient D X Z B) ν where
  S := attach g B (fun d x => p.S (d,x))
  idx := p.idx
  formal := p.formal
  u := p.u
  mass := p.mass
  M := p.M
  shift_zero := p.shift_zero
  nonneg := p.nonneg

theorem at_one (g : D → ∀ i, Z i) (B : I → Finset Plane) (p : Present K (D × X) ν)
    (hs : atOne p.S = Function.uncurry S) :
    atOne (bodyState g B p).S = attach g B S := by
  funext x
  unfold atOne
  simp only [bodyState,attach]
  split
  · exact congrFun hs (x.1.1,x.1.2)
  simp

variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [Fintype X]

/-- There is exactly one compatible tuple of record entries for any given
letter and body index. The sum on the fiber is unchanged. -/
theorem fiber_sum {A : Type} [Zero A] (F : A → ℝ) (hF : F 0 = 0)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) (T : D → X → A) (d : D) :
    (∑ x ∈ Finset.univ.filter (fun x : Ambient D X Z B => read x = d),
      F (attach g B T x)) = ∑ y, F (T d y) := by
  rw [Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single_of_mem (fun i (_ : ↥(B i)) => g d i) (Finset.mem_univ _)]
    · simp [read,attach]
    intro z _ hz
    have hn : ¬∀ i j, z i j = g d i := fun he => hz (funext fun i => funext (he i))
    simp only [read,ite_true,attach,ite_eq_right hn,hF]
  intro e _ he
  simp [read,he]

end
end Erdos366.Rear
