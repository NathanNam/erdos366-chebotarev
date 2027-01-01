import BN78Digits

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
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
variable {F : Type} [Field F] (P : PlaceData F)

theorem inject_word (n : ℕ) : Function.Injective (wordMap P n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro a b h
    have e : P.t ^ (n+1) ∣ evaluate P (n+1) a - evaluate P (n+1) b := (reduces P _ _).mp h
    rw [eval_succ,eval_succ,pow_succ'] at e
    have f := (P.ker _).mpr (dvd_trans (dvd_mul_right _ _) e)
    have z : P.res P.t = 0 := (P.ker P.t).mpr dvd_rfl
    simp only [map_sub,map_add,map_mul,P.sectionLaw,z,zero_mul,add_zero,sub_eq_zero] at f
    rw [f,add_sub_add_left_eq_sub,← mul_sub] at e
    have tail : (fun i : Fin n => a i.succ) = (fun i : Fin n => b i.succ) :=
      ih ((reduces P _ _).mpr ((mul_dvd_mul_iff_left P.nz).mp e))
    funext i
    exact Fin.cases f (fun j => congrFun tail j) i

def wordEquiv (n : ℕ) : (Fin n → F) ≃ Cut P n :=
  Equiv.ofBijective (wordMap P n) ⟨inject_word P n,by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨_, (reads_back P n x).symm⟩⟩

theorem digit_mk (n : ℕ) (x : P.O) :
    (wordEquiv P n).symm (reduceAt P n x) = fun i => digit P x i.val := by
  apply (wordEquiv P n).injective
  rw [Equiv.apply_symm_apply]
  exact reads_back P n x

theorem truncated_sum (j : ℕ) (x : P.O) :
    reduceAt P (j+1) x =
      ((List.finRange (j+1)).map fun i => uniform P j ^ i.val *
        reduceAt P (j+1) (P.rep (digit P x i.val))).sum := by
  rw [← List.ofFn_eq_map,List.sum_ofFn,reads_back]
  simp only [wordMap,evaluate,map_sum,map_mul,map_pow,uniform]

end
end Erdos366.AgreeGate
