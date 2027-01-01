import SK160Kernel
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

open Spectral93
def spanCost (D : ℝ × ℝ) := linCost D.2 - linCost D.1

def feeCell (s : ℝ) (z : ℕ → ℝ) (m : ℕ) := (s * cellLeft z m,s * cellRight z m)

private theorem sumTriangle (h : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ range N, ∑ k ∈ range N, h m k) =
      (∑ m ∈ range N, h m m) +
      ∑ m ∈ range N, ∑ k ∈ range m, (h m k + h k m) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,sum_add_distrib]
    simp only [sum_add_distrib] at ih
    rw [ih]
    ring

variable {N : ℕ} {z : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
  (hz : 0 < z 0) (hm : StrictMonoOn z (Set.Iic N))

include hz hm in
theorem feeCell_order {m : ℕ} (h : m < N) :
    0 < cellLeft z m ∧ cellLeft z m ≤ cellRight z m := by
  have h₀ : 0 < z m := hz.trans_le (hm.monotoneOn (Nat.zero_le N)
    h.le (Nat.zero_le _))
  have h₁ := hm (show m ≤ N from h.le) (show m+1 ≤ N from h) (Nat.lt_succ_self m)
  exact ⟨one_div_pos.mpr (h₀.trans h₁), one_div_le_one_div_of_le h₀ h₁.le⟩

include hs hz hm in
theorem feeCell_label (c u : ℕ → ℝ) (hc : ∀ m, m < N → c m ^ 2 = c m) :
    ((∑ m ∈ range N, c m * spanCost (feeCell s z m)) -
      ((∑ m ∈ range N, ∑ k ∈ range N, c m * (c k *
          rawBetween (feeCell s z m) (feeCell s z k))) +
       (∑ m ∈ range N, ∑ k ∈ range N, c m * (u k *
          rawBetween (feeCell s z m) (mirror (feeCell s z k))))) / 2) / 2 =
    s * rawLabel N z c u := by
  have diag (m : ℕ) (h : m ∈ range N) :
      c m * spanCost (feeCell s z m) - c m * (c m *
         rawBetween (feeCell s z m) (feeCell s z m)) / 2 =
      2 * s * rawDiag z c m := by
    have hr := (feeCell_order hz hm (mem_range.mp h)).2
    have hD : (feeCell s z m).1 ≤ (feeCell s z m).2 := mul_le_mul_of_nonneg_left hr hs.le
    have he := rawSelf (feeCell s z m) hD
    change _ = spanCost (feeCell s z m) - _ at he
    rw [show c m * (c m * rawBetween (feeCell s z m) (feeCell s z m)) =
      c m * rawBetween (feeCell s z m) (feeCell s z m) by
        rw [← mul_assoc, ← sq,hc m (mem_range.mp h)], mul_div_assoc (c m),← mul_sub,← he,
      feeCell,oneScale hs]
    simp only [rawDiag,rawOne,Spectral93.F,hc m (mem_range.mp h)]
    ring
  have cross (m : ℕ) (h : m ∈ range N) (k : ℕ) (hk : k ∈ range m) :
      c m * (c k * rawBetween (feeCell s z m) (feeCell s z k)) +
      c k * (c m * rawBetween (feeCell s z k) (feeCell s z m)) =
      -(4*s) * gridCross z c m k := by
    have hmn := mem_range.mp h
    have hkm := mem_range.mp hk
    have ha := (feeCell_order hz hm hmn).2
    have hb := (feeCell_order hz hm (hkm.trans hmn)).2
    have hsep : cellRight z m ≤ cellLeft z k :=
        one_div_le_one_div_of_le
          (hz.trans_le (hm.monotoneOn (Nat.zero_le _) (show k+1 ≤ N by omega) (Nat.zero_le _)))
          (hm.monotoneOn (show k+1 ≤ N by omega) hmn.le (show k+1 ≤ m from hkm))
    rw [rawSymm (feeCell s z k),feeCell,feeCell,betweenScale hs ha hsep hb,
      gridCross,crossSource,cross_integral ha hsep hb,Spectral93.cross]
    ring
  have ref (m : ℕ) (h : m ∈ range N) (k : ℕ) (hk : k ∈ range N) :
      c m * (u k * rawBetween (feeCell s z m) (mirror (feeCell s z k))) =
        4*s * gridReflect z c u m k := by
    obtain ⟨hx,hy⟩ := feeCell_order hz hm (mem_range.mp h)
    obtain ⟨ha,hb⟩ := feeCell_order hz hm (mem_range.mp hk)
    rw [feeCell,feeCell,mirrorScale hs hx hy ha hb,gridReflect,reflectionSource,
      reflection_integral hx (hx.trans_le hy) ha hb,Spectral93.reflection]
    ring
  have hd := sum_congr rfl diag
  rw [sum_sub_distrib,← sum_div,← mul_sum] at hd
  have hcross := sum_congr rfl fun m h => sum_congr rfl (cross m h)
  have href := sum_congr rfl fun m h => sum_congr rfl (ref m h)
  simp only [← mul_sum] at hcross
  conv_rhs at href => simp only [← mul_sum]
  rw [sumTriangle (fun m k => c m * (c k * rawBetween (feeCell s z m) (feeCell s z k))),
    hcross,href,rawLabel]
  linarith only [hd]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spanCost
#print axioms Erdos366.Skeleton.Neutral.feeCell
#print axioms Erdos366.Skeleton.Neutral.feeCell_order
#print axioms Erdos366.Skeleton.Neutral.feeCell_label
