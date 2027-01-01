import BN78Local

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

theorem exists_tail (x : P.O) : ∃ y, x - P.rep (P.res x) = P.t*y :=
  (P.ker _).mp (by rw [map_sub,P.sectionLaw,sub_self])

def dropDigit (x : P.O) : P.O := Classical.choose (exists_tail P x)

def digit (x : P.O) : ℕ → F
  | 0 => P.res x
  | i+1 => digit (dropDigit P x) i

def evaluate (n : ℕ) (a : Fin n → F) : P.O :=
  ∑ i : Fin n, P.t ^ i.val * P.rep (a i)

theorem eval_succ {n : ℕ} (w : Fin (n+1) → F) :
    evaluate P (n+1) w = P.rep (w 0) + P.t * evaluate P n (fun i => w i.succ) := by
  rw [evaluate,Fin.sum_univ_succ,evaluate,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

theorem expansion (n : ℕ) (x : P.O) :
    P.t ^ n ∣ x - evaluate P n (fun i => digit P x i.val) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,e⟩ := ih (dropDigit P x)
    have a : x - P.rep (P.res x) = P.t * dropDigit P x := Classical.choose_spec (exists_tail P x)
    refine ⟨y,?_⟩
    rw [eval_succ,pow_succ']
    simp only [Fin.val_zero,Fin.val_succ,digit]
    linear_combination a + P.t * e

def wordMap (n : ℕ) (a : Fin n → F) := reduceAt P n (evaluate P n a)

theorem reads_back (n : ℕ) (x : P.O) :
    reduceAt P n x = wordMap P n (fun i => digit P x i.val) :=
  (reduces P _ _).mpr (expansion P n x)

instance finiteCut [Finite F] (n : ℕ) : Finite (Cut P n) := by
  apply Finite.of_surjective (wordMap P n)
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨_, (reads_back P n x).symm⟩

end
end Erdos366.AgreeGate
