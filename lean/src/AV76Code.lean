import AU76Taps
import AU76Supply


namespace Erdos366.Literal
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

abbrev Digits (ι : Type) (r : ℕ) := ι → ZMod (modulus r)

def encode (ι : Type) (r : ℕ) : Vec ι →+ Digits ι r :=
  AddMonoidHom.mk' (fun v i => (v i : ZMod (modulus r))) (by
    intro x y
    funext i
    simp)

def decode {ι : Type} {r : ℕ} (v : Digits ι r) : Vec ι := fun i => center (v i)

variable {ι Y : Type} {r : ℕ} {V : ℝ} {v : Y → Vec ι}

theorem section_right (x : Digits ι r) : encode ι r (decode x) = x :=
  funext fun i => residue (x i)

def Fits (v : Y → Vec ι) (r : ℕ) := ∀ y i, (v y i).natAbs ≤ r

theorem recover_table (hv : Fits v r) (y : Y) : decode (encode ι r (v y)) = v y :=
  funext fun i => exact_center _ (hv y i)

theorem separates (hv : Fits v r) (y y' : Y) (e : encode ι r (v y) = encode ι r (v y')) :
    v y = v y' :=
  (recover_table hv y).symm.trans ((congrArg decode e).trans (recover_table hv y'))

theorem choose_modulus (hV : 0 ≤ V) (hv : ∀ y, Bound V (v y)) :
    ∃ r, 2 ≤ modulus r ∧ (modulus r : ℝ) ≤ 4 * Real.exp V ∧ Fits v r := by
  obtain ⟨r,h₁,h₂⟩ := odd_modulus hV (le_refl (Real.log 2))
  refine ⟨r,?_,?_,fun y i => (fits le_rfl h₁ _ (hv y i)).1⟩
  · have h : (2 : ℝ) ≤ modulus r :=
      le_trans ((Real.log_le_iff_le_exp (by norm_num)).mp (le_add_of_nonneg_left hV)) h₁
    exact_mod_cast h
  · rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at h₂
    linarith

theorem finite_table [Finite Y] [Finite ι] (v : Y → Vec ι) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ y y', (∀ i, (v y i : ZMod N) = (v y' i : ZMod N)) → v y = v y' := by
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite ι
  let r := Finset.univ.sup (fun a : Y × ι => (v a.1 a.2).natAbs) + 1
  have h : Fits v r := by
    intro y i
    exact le_trans (Finset.le_sup (f := fun a : Y × ι => (v a.1 a.2).natAbs)
      (Finset.mem_univ (y,i))) (Nat.le_succ _)
  exact ⟨modulus r,by unfold modulus r; omega,fun y y' e => separates h y y' (funext e)⟩

end
end Erdos366.Literal
