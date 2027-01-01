import SK800End
import SK801End
import SK802End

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


open Finset Real Matrix Erdos366.Register
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000

theorem sublist803 {h H Z : ℝ} (hh : 0 ≤ h) (he : h ≤ H) :
    h * (sqrt (2*Z^2+h^2)+h) ≤ H * (sqrt (2*Z^2+H^2)+H) :=
  mul_le_mul he (add_le_add (sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ hh he 2))) he)
    (add_nonneg (sqrt_nonneg _) hh) (hh.trans he)

theorem ledger803 {A P C r V Tr y Z t B : ℝ} (hr : 0 ≤ r) (hz : 0 < Z)
    (ht : y^2 + t ≤ Z^2) (hb : Z^2 ≤ B)
    (hc : P - C + Tr/(2*Z^2) ≤ r/(2*Z^2)*(1 + t)) :
    A - C + r*log Z + (r*V + Tr)/(2*Z^2) ≤
    (A - P + r/2) + r/2 * log B + r * (1 + V - y^2)/(2*Z^2) := by
  have hl := log_le_log (pow_pos hz 2) hb
  rw [log_pow] at hl
  push_cast at hl
  have hlog := mul_le_mul_of_nonneg_left hl hr
  have h₁ := mul_le_mul_of_nonneg_left ht hr
  have h₂ := mul_le_mul_of_nonneg_left hlog (sq_nonneg Z)
  field_simp at hc ⊢
  linarith only [hc,h₁,h₂]

theorem uniform803 {y H b : ℝ} (hy : 0 < y) (hb : 0 ≤ b)
    (hH : b ≤ 2*H) (hr : 4*b ≤ y) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ {h : ℕ}, (h : ℝ) ≤ b → ∀ s : Spacing.Data (h+1),
      ∃ G K L U : Matrix (Fin (h+1)) (Fin (h+1)) ℝ,
        s.admissible G K L U ∧ s.quad G K ∧ ∀ V : ℝ,
        (∑ i, (head758 (s.p i) - head758 (s.q i))) - s.cost L U + s.r * log Z +
          (s.r * V + G.trace)/(2*Z^2) ≤
        interaction802 s + s.r/2 * log (y^2 + jointConstant*H*y) +
          s.r * (1 + V - y^2)/(2*Z^2) := by
  obtain ⟨Z,hz,ht,hu⟩ := refinement801 hy hb hH hr
  refine ⟨Z,hz,?_⟩
  intro h hh s
  obtain ⟨G,K,L,U,ha,hq,hc⟩ := spacing800 s Z hz
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hc
  refine ⟨G,K,L,U,ha,hq,fun V => ?_⟩
  have hw : 0 ≤ s.r := sum_nonneg fun i _ => (sub_pos.mpr (s.width i)).le
  have h₁ := ledger803 (A:=∑ i, (head758 (s.p i) - head758 (s.q i))) (V:=V)
    hw hz ((add_le_add le_rfl (sublist803 (Nat.cast_nonneg h) hh)).trans ht) hu hc
  rw [centered802,sub_add_cancel] at h₁
  exact h₁

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sublist803
#print axioms Erdos366.Skeleton.Neutral.ledger803
#print axioms Erdos366.Skeleton.Neutral.uniform803
