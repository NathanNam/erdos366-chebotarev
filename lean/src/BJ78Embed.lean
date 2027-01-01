import BJ78Row
import BJ78Label

namespace Erdos366.BinaryGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

variable {F : Type} [Field F] {n N : ℕ}

/-- Embed in the fixed output block, with zero coordinates outside the
available interval. This is additive even for nonprime fields. -/
def packIn (F : Type) [Field F] (n N : ℕ) : Vec n F →+ Letter F N where
  toFun x _ j := atIndex x j.val
  map_zero' := by funext v j; simp [atIndex]
  map_add' x y := by funext v j; simp [atIndex]; split <;> simp

def slot (F : Type) [Field F] (N : ℕ) (j : Fin N) : Letter F N →+ F :=
  getCoeff (fun _ : Unit => N) (fun _ _ : Unit => F) () j.val ()

def op (F : Type) [Field F] (N : ℕ) : Letter F N →+ Letter F N →+ Letter F N :=
  coeffProduct (fun _ : Unit => N) (fun _ _ : Unit => F) ()

theorem lookup (h : n ≤ N) (x : Vec n F) (i : ℕ) :
    getCoeff (fun _ : Unit => N) (fun _ _ : Unit => F) () i () (packIn F n N x) =
      atIndex x i := by
  by_cases j : i < N
  · simp only [getCoeff,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left j]
    rfl
  · have a : ¬ i < n := by omega
    simp [getCoeff,j,atIndex,a]

theorem lookup_slot (x : Letter F N) (j : Fin N) :
    slot F N j x = x () j := by simp [slot,getCoeff,j.isLt]

theorem pack_full (x : Vec n F) (j : Fin n) :
    slot F n j (packIn F n n x) = x j := by
  rw [lookup_slot]
  simp [packIn,atIndex]

theorem op_eq (x y : Vec n F) (h : 2*n ≤ N) :
    op F N (packIn F n N x) (packIn F n N y) =
      packIn F (2*n) N (convolution n F x y) := by
  funext v j
  cases v
  rw [← lookup_slot (op F N (packIn F n N x) (packIn F n N y)) j]
  unfold op slot
  rw [coefficient_law () j.val j.isLt]
  simp only [lookup (show n ≤ N by omega),diag_sum]
  change _ = atIndex (convolution n F x y) j.val
  unfold atIndex
  split
  · rfl
  · exact Segre.coeff_of_ge _ (by omega)

theorem last_zero (x y : Vec n F) (j : Fin N) (hn : 2*n ≤ N) (hj : 2*n-1 ≤ j.val) :
    slot F N j (op F N (packIn F n N x) (packIn F n N y)) = 0 := by
  unfold slot op
  rw [coefficient_law () j.val j.isLt]
  simp only [lookup (show n ≤ N by omega),diag_sum]
  exact Segre.coeff_of_ge _ hj

end
end Erdos366.BinaryGate
