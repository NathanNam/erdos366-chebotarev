import BalanceWindow
import FinishDirect

/-! Restrict to the exact prime set for the coefficient. The lower
bound on a sum of local balances remains an explicit assumption. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

open Weighted93
set_option exponentiation.threshold 1100
variable {a : ℕ}

def JointComparison : Prop :=
  ∀ (a : ℕ) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (u : E), 2^125 < a^2 → Instance a E e u (arithSet a) →
    let x := 1-u
    let y := fixedZ E-(fixedZ E)^2*u
    ∀ T : Family E, Core a (arithSet a) x y T →
      threshold a x y ≤ ∑ p ∈ arithSet a, localBalance x y T p

def SimpleComparison : Prop :=
  ∀ (a : ℕ) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (u : E), 2^125 < a^2 → Instance a E e u (arithSet a) →
    let x := 1-u
    let y := fixedZ E-(fixedZ E)^2*u
    ∀ T : Family E, Core a (arithSet a) x y T →
      baseLine a + 1.3555 ≤ ∑ p ∈ arithSet a, localBalance x y T p

theorem joint_of_box (q : Comparison200) : JointComparison := by
  intro a E _ _ _ e u _ hi
  dsimp only
  intro T ht
  have hg := interior200_iff.mp q a E e u (arithSet a) hi T ht
  obtain ⟨ha,_,_,_,_,hz,hu,hn,_⟩ := hi
  exact (balance_criterion ha hz hu (nonrational hn) T).mp hg

theorem joint_of_stable (q : StableComparison) : JointComparison :=
  joint_of_box (relax_box (box_of_stable q))

theorem joint_of_simple (q : SimpleComparison) : JointComparison := by
  intro a E _ _ _ e u h125 hi
  dsimp only
  intro T ht
  have hs := q a E e u h125 hi T ht
  obtain ⟨ha,_,_,hk,_,hz,hu,hn,ho⟩ := hi
  exact (threshold_window ha e hk hz hu (nonrational hn) ho).2.le.trans hs

theorem flex_joint (q : JointComparison) (ha : 2^60 ≤ a) (hb : a < 2^456)
    (hs : PrimeRange (arithSet a)) (h125 : 2^125 < a^2) :
    FlexPoint (-(a:ℤ)) (arithSet a) (0.0514 + tail200 a - 1/600) := by
  intro E _ _ _ e Z u hk hz hu hn ho T ht
  obtain ⟨v,hv,U,hw,he,hn',ho',ht',hg,hh⟩ := octet_transfer hz hu hn ho ht
  have hi : Instance a E e v (arithSet a) := ⟨ha,hb,hs,hk,hv,hw,he,hn',ho'⟩
  have hb' : boxSum (arithSet a) (1-v) (fixedZ E-(fixedZ E)^2*v) ≤
      relaxedTarget a (1-v) (fixedZ E-(fixedZ E)^2*v) (arithSet a) := by
    by_contra! hf
    obtain ⟨V,hV,_⟩ := core_of_failure hi ((target_le_200 hi).trans_lt hf)
    rw [← hV.2.1] at hf
    exact hf.not_ge ((balance_criterion ha hw he (nonrational hn') V).mpr
      (q a E e v h125 hi V hV))
  have h0 : 0 ≤ 0.051 + tail200 a := add_nonneg (by norm_num) (le_max_left ..)
  have h := box_control_delta h0 (nonrational hn') ho' ht' hs.2.2 (cover_degree_le hk hw)
    ((cover_height_fourteen ha hb.le e hk hw he).trans (by norm_num)) hb'
  unfold Target at h
  rw [hg,hh] at h
  linarith only [h]


theorem finish_joint (q : JointComparison) (scan : Predecessors200) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  obtain ⟨hu,hs⟩ := candidate_support hn h2 h3
  obtain ⟨hw,h125,ha⟩ := outside200 scan hn h2 h3
  have h : Neighbours (n+1) n := ⟨Nat.succ_pos _,hn,h3,h2,.inr rfl⟩
  have hv : FlexPoint (-((n+1:ℕ):ℤ)) ((primes (n+1) n).subtype Nat.Prime)
      (0.0514 + tail200 (n+1) - 1/600) := flex_joint q ha.le hu hs h125
  rw [← show orient (n+1) n = -((n+1:ℕ):ℤ) from by simp [orient]] at hv
  have hupper := cover_step_flex (by omega) h hv
  unfold tail200 at hupper
  linarith only [hupper,violation200sharp ha.le h hw.le]

theorem finish_simple (q : SimpleComparison) (scan : Predecessors200) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  finish_joint (joint_of_simple q) scan

end
end Global366

#print Global366.JointComparison
#print Global366.SimpleComparison
#check Global366.finish_joint
#check Global366.finish_simple
#print axioms Global366.joint_of_box
#print axioms Global366.joint_of_stable
#print axioms Global366.joint_of_simple
#print axioms Global366.flex_joint
#print axioms Global366.finish_joint
#print axioms Global366.finish_simple
