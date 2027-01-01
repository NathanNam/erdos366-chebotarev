import CubeBase
import CubeJet

namespace CubeTail366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Three366 QuarticGlobal
variable {p : Nat.Primes} {w C s Y : PadicAlgCl p.val} {t : ℝ}

theorem unit_of_nat {a : ℕ} (h : ¬p.val ∣ a) :
    JExact (a:PadicAlgCl p.val) 0 0 := by
  have nz : a ≠ 0 := fun e => h (by rw [e]; exact dvd_zero _)
  have k := (OcticInput.intVal p (B:=(a:ℤ)) (by omega)).val
  simp only [Int.cast_natCast,Int.natAbs_natCast,Nat.factorization_eq_zero_of_not_dvd h,
    Nat.cast_zero] at k
  exact (JBound.natCast a).exact k

theorem local_score (hp : p.val=3) {b : ℕ} (hb : b % 9=4)
    (hsq : Y^2 = -(b:PadicAlgCl p.val)) (hw : VExact p.val w t)
    (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) (q : ℝ) :
    hex.Local p q w (-1/2 - (1/3)*t) := by
  have h1 : JExact ((b:PadicAlgCl p.val)+1) 0 0 := by
    simpa using unit_of_nat (p:=p) (a:=b+1) (by rw [hp]; omega)
  have hy : JExact Y 0 0 := by
    have k := (unit_of_nat (p:=p) (a:=b) (by rw [hp]; omega)).neg
    rw [← hsq] at k
    have two : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
      (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
    simpa using (k.mono (show (0:ℝ)-0 ≤ 0 by norm_num)).of_pow two
  have hu : VExact p.val (Y+1) 0 ∧ VExact p.val (Y-1) 0 := by
    have e : (Y+1)*(Y-1) = -((b:PadicAlgCl p.val)+1) := by linear_combination hsq
    have u := h1.val.neg
    rw [← e] at u
    obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul u.ne)
    obtain ⟨c,hc⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul u.ne)
    have z := (ha.mul hc).unique u
    have x := ha.bound_iff.mp (hy.val.bound.add VExact.one.bound)
    have y := hc.bound_iff.mp (hy.val.bound.sub VExact.one.bound)
    exact ⟨by rwa [show a=0 by linarith] at ha,by rwa [show c=0 by linarith] at hc⟩
  obtain ⟨jet,lo,hi⟩ := unmarked_jet hp hw hy.bound hu eq
  rcases dichotomy hp hw hy.val lo hi eq with e | e
  · subst t
    refine Local.inactive (m:=0) (D:=0) (by simpa using jet) le_rfl ?_
    norm_num [hp,vd,wild,Shape.n]
  · subst t
    have j := nonunit hp hb h1 hy hsq jet eq
    refine Local.inactive (m:=1) (D:=2/3) (by rw [show (1:ℝ)-2/3=1/3 by norm_num]; exact j)
      (by norm_num) ?_
    norm_num [hp,vd,wild,Shape.n]

theorem four_score {X : Qbar} {u : Fin 4 → Qbar}
    (h : Factored X u) (hp : p.val=3) {b : ℕ} (hb : b % 9=4)
    (hx : X^2 = -(b:Qbar)) (σ : Qbar →+* PadicAlgCl p.val) :
    OcticScore.Gains σ u (-3) := by
  refine ⟨fun i => -1/2 - 1/3*padVal (σ (u i)), fun i => ?_, ?_⟩
  · have v := vExact_padVal ((map_ne_zero_iff σ σ.injective).mpr (h.nz i))
    have hs : (σ X)^2=-(b:PadicAlgCl p.val) := by rw [← map_pow,hx,map_neg,map_natCast]
    exact local_score hp hb hs v (h.map σ i) _
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,h.sum p σ,ite_eq_left hp]
    norm_num [Finset.sum_const]

end
end CubeTail366
#print axioms CubeTail366.unit_of_nat
#print axioms CubeTail366.local_score
#print axioms CubeTail366.four_score
