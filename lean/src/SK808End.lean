import SK804End
import SK806End
import SK807End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Real Finset Matrix Erdos366.Register Erdos366.Chain Erdos366.Noise
variable {k : ℕ} {I X : Type} [Fintype X] (s : Spacing.Data k) (b : Link I (Fin k))
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem energy808 {r : ℝ} (hq : ∀ z : ℂ, (star (s.x z) ⬝ᵥ b.G *ᵥ s.x z -
    s.x z ⬝ᵥ b.K *ᵥ s.x z).re = r * ‖z‖^2) (f : X → ℂ) :
    charge746 b (fun x => s.x (f x)) = (r * rmean (fun x => ‖f x‖^2) + b.G.trace.re)/2 := by
  have hh (x : X) := hq (f x)
  simp only [Complex.sub_re] at hh
  rw [charge746]
  simp only [hh,rmean,← mul_sum]
  rw [mul_left_comm _ r]

theorem debit808 (Z : ℝ) {L U : Matrix (Fin k) (Fin k) ℝ}
    (hL : b.L = lift648 L) (hU : b.U = lift648 U) :
    tax807 (fun i => Z^2*s.p i) (fun i => Z^2*s.q i) b =
    (∑ i, (head758 (Z^2*s.p i) - head758 (Z^2*s.q i))) - Z^2 * s.cost L U := by
  rw [tax807,hL,hU,Spacing.Data.cost,mul_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [mul_add,← mul_assoc,← mul_assoc]
  rfl

theorem apply808 (Z C : ℝ) {L U G : Matrix (Fin k) (Fin k) ℝ}
    (hL : b.L = lift648 L) (hU : b.U = lift648 U) (hG : b.G.trace.re = G.trace)
    (hq : ∀ z : ℂ, (star (s.x z) ⬝ᵥ b.G *ᵥ s.x z -
        s.x z ⬝ᵥ b.K *ᵥ s.x z).re = s.r * ‖z‖^2) (f : X → ℂ)
    (hh : (∑ i, (head758 (Z^2*s.p i) - head758 (Z^2*s.q i))) +
      ((s.r * rmean (fun x => ‖f x‖^2) + G.trace)/2 - Z^2*s.cost L U) ≤ C) :
    tax807 (fun i => Z^2*s.p i) (fun i => Z^2*s.q i) b +
      charge746 b (fun x => s.x (f x)) ≤ C := by
  rw [debit808 s b Z hL hU, energy808 s b hq, hG]
  linarith only [hh]

theorem priced808 {y H B : ℝ} (hy : 0 < y) (hb : 0 ≤ B)
    (hH : B ≤ 2*H) (hr : 4*B ≤ y) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ {h : ℕ}, (h : ℝ) ≤ B → ∀ (t : Spacing.Data (h+1))
      {u : ℝ} (_hu : 0 < u) (e : Fin (h+1) → I) (l g : Fin (h+1) → ℝ),
      Function.Injective g →
      (∀ i j, l i < l j → t.p j < t.p i) →
      (∀ i j, g i < g j → t.q j < t.q i) →
      ∃ w : Link I (Fin (h+1)), w.e = e ∧ w.l = g ∧
        (∀ i, 0 < (w.L i i).re ∧ ((w.L i i).re : ℂ) = w.L i i) ∧
        (∀ i, 0 < (w.U i i).re ∧ ((w.U i i).re : ℂ) = w.U i i) ∧
        (∀ j i, w.L j i ≠ 0 → l i ≤ l j) ∧
        ∀ f : X → ℂ,
          tax807 (fun i => Z^2*u*t.p i) (fun i => Z^2*u*t.q i) w +
            charge746 w (fun x => t.x (f x)) ≤
          Z^2*u * (interaction802 t + t.r/2 * log (y^2 + jointConstant*H*y) +
            t.r * (1 + rmean (fun x => ‖f x‖^2) - y^2)/(2*Z^2)) := by
  obtain ⟨Z,hz,h₁⟩ := physical806 hy hb hH hr
  refine ⟨Z,hz,?_⟩
  intro h hh t u hu e l g hi hl hg
  let a := stretch805 t hu
  obtain ⟨G,K,L,U,ha,hq,hc⟩ := h₁ hh t hu
  have hl' (i j) (e₁ : l i < l j) : a.p j < a.p i := by
    unfold a
    rw [(endpoints805 t hu j).1,(endpoints805 t hu i).1]
    exact mul_lt_mul_of_pos_left (hl _ _ e₁) hu
  have hg' (i j) (e₁ : g i < g j) : a.q j < a.q i := by
    unfold a
    rw [(endpoints805 t hu j).2.1,(endpoints805 t hu i).2.1]
    exact mul_lt_mul_of_pos_left (hg _ _ e₁) hu
  obtain ⟨w,we,wg,wL,wU,lpos,upos,hlo,htr,hquad⟩ :=
    chain804 a e l g (Nat.succ_pos h) ha hq hi hl' hg'
  refine ⟨w,we,wg,?_,?_,hlo,fun f => ?_⟩
  · rw [wL]
    exact fun i => ⟨lpos i,rfl⟩
  · rw [wU]
    exact fun i => ⟨upos i,rfl⟩
  have hfee := apply808 a w Z _ wL wU htr hquad f (hc _)
  have he (z : ℂ) : a.x z = t.x z := funext fun i => (endpoints805 t hu i).2.2 z
  simp only [he,show a.p = fun i => u*t.p i from funext fun i => (endpoints805 t hu i).1,
    show a.q = fun i => u*t.q i from funext fun i => (endpoints805 t hu i).2.1,
    ← mul_assoc] at hfee
  simpa only [← mul_assoc] using hfee

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.energy808
#print axioms Erdos366.Skeleton.Neutral.debit808
#print axioms Erdos366.Skeleton.Neutral.apply808
#print axioms Erdos366.Skeleton.Neutral.priced808
