import SK386Pot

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


open Finset
variable {N : ℕ}

theorem chain386 (w m R : Fin (N+1) → ℝ) (T A d y : Fin N → ℝ) (α : ℝ)
    (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i)
    (hl : m (Fin.last N) = w (Fin.last N))
    (he : ∀ i : Fin N, m i.castSucc = w i.castSucc - w i.succ)
    (hA : ∀ i, 0 < A i) (hd : ∀ i, 0 < d i) (hy : ∀ i, 0 < y i)
    (hr : ∀ i : Fin N, R i.castSucc = y i / Real.sqrt (m i.castSucc * A i))
    (hf : R (Fin.last N) = 1/Real.sqrt (w (Fin.last N)))
    (ht : ∀ i, T i = Real.sqrt (d i)) :
    w 0/2 +
       (∑ i : Fin N, (m i.castSucc*Real.log (A i) + w i.succ*Real.log (d i))/2) -
       (w 0*(-Real.log (w 0*Real.exp (-2*α))/2) - (∑ i, m i * Real.log (R i)) +
         ∑ i : Fin N, w i.succ*Real.log (T i)) + w 0*PowerPrice.lossRate α =
      (∑ i : Fin N, (rawOne (w i.succ,w i.castSucc)/2 + m i.castSucc*Real.log (y i))) +
      w 0*Real.exp (-2*α)/2 + w (Fin.last N)*(1-Real.eulerMascheroniConstant)/2 := by
  have hlive (i : Fin N) :
      (m i.castSucc*Real.log (A i) + w i.succ*Real.log (d i))/2 +
        m i.castSucc*Real.log (R i.castSucc) - w i.succ*Real.log (T i) =
      (rawOne (w i.succ,w i.castSucc)/2 + m i.castSucc*Real.log (y i)) +
        (value386 (w i.succ) - value386 (w i.castSucc)) := by
    rw [hr,ht,live386 _ _ _ _ _ _ (hm _) (hA _) (hd _) (hy _) (he i)]
    ring
  have h := sum_congr (s₁:=univ) rfl (fun i _ => hlive i)
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,telescope386] at h
  rw [Fin.sum_univ_castSucc (fun i => m i * Real.log (R i)),hl,hf]
  linarith only [h,head386 α (hw 0),tail386 (hw (Fin.last N))]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain386
