import SK1457End
import SK808End
import SK918End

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


open Real Finset Matrix Erdos366.Register
set_option maxHeartbeats 5000000
set_option maxRecDepth 28000

def slope1458 (H Z V : ℝ) : ℝ :=
  log (Z^2) + (1 + V + H * (sqrt (2*Z^2+H^2)+H))/Z^2 - 1

theorem ledger1458 {A P C r V Tr Z t : ℝ} (hz : 0 < Z)
    (hc : P - C + Tr/(2*Z^2) ≤ r/(2*Z^2)*(1 + t)) :
    A - C + r*log Z + (r*V + Tr)/(2*Z^2) ≤
    (A - P + r/2) + r/2 * (log (Z^2) + (1+V+t)/Z^2 - 1) := by
  rw [log_pow]
  push_cast
  field_simp at hc ⊢
  linarith only [hc]

theorem direct1458 {k : ℕ} (hk : 0 < k) (s : Spacing.Data k)
    {H Z : ℝ} (hh : (k : ℝ)-1 ≤ H) (hz : 0 < Z) :
    ∃ G K L U : Matrix (Fin k) (Fin k) ℝ,
      s.admissible G K L U ∧ s.quad G K ∧ ∀ V : ℝ,
        (∑ i, (head758 (s.p i) - head758 (s.q i))) - s.cost L U + s.r * log Z +
          (s.r * V + G.trace)/(2*Z^2) ≤
        interaction802 s + s.r/2 * slope1458 H Z V := by
  obtain ⟨G,K,L,U,ha,hq,hc⟩ := registered800 hk s Z hz
  refine ⟨G,K,L,U,ha,hq,fun V => ?_⟩
  have hw : 0 ≤ s.r := sum_nonneg fun i _ => (sub_pos.mpr (s.width i)).le
  have hp : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k from hk))
  have hv := hc.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sublist803 (Z:=Z) hp hh)) (div_nonneg hw (by positivity)))
  have h₁ := ledger1458 (A:=∑ i, (head758 (s.p i) - head758 (s.q i))) (V:=V) hz hv
  rw [centered802,sub_add_cancel] at h₁
  exact h₁

theorem scaled1458 {k : ℕ} (hk : 0 < k) (s : Spacing.Data k)
    {H Z u : ℝ} (hh : (k:ℝ)-1 ≤ H) (hz : 0 < Z) (hu : 0 < u) :
    let t := stretch805 s hu
    ∃ G K L U : Matrix (Fin k) (Fin k) ℝ,
      t.admissible G K L U ∧ t.quad G K ∧ ∀ V : ℝ,
        (∑ i, (head758 (Z^2*t.p i) - head758 (Z^2*t.q i))) +
          ((t.r * V + G.trace)/2 - Z^2*t.cost L U) ≤
        Z^2*u * (interaction802 s + s.r/2 * slope1458 H Z V) := by
  intro t
  obtain ⟨G,K,L,U,ha,hq,hc⟩ := direct1458 hk t hh hz
  refine ⟨G,K,L,U,ha,hq,fun V => ?_⟩
  have hv := mul_le_mul_of_nonneg_left (hc V) (sq_nonneg Z)
  have h₁ : interaction802 t = u * interaction802 s := interaction805 s hu
  have h₂ : t.r = u * s.r := size805 s hu
  rw [h₁,h₂] at hv
  rw [heads806 t hz,h₂]
  field_simp at hv ⊢
  linarith only [hv]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slope1458
#print axioms Erdos366.Skeleton.Neutral.ledger1458
#print axioms Erdos366.Skeleton.Neutral.direct1458
#print axioms Erdos366.Skeleton.Neutral.scaled1458
