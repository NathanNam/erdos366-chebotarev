import SK139Spacing
import SK740End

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


open Finset Matrix Erdos366.Register Erdos366.A6
variable {k : ℕ} (s : Spacing.Data k)
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

theorem order784 {i j : Fin k} (hij : i < j) : s.b i ≤ s.a j := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction j using Fin.inductionOn with
    | zero => exact False.elim ((Fin.not_lt_zero _) hij)
    | succ j ih =>
      have h := s.ordered j.castSucc j.succ rfl
      rcases lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hij) with e|e
      · exact ((ih e).trans (s.width _).le).trans h
      · exact e.symm ▸ h

theorem inward784 (hk : 0 < k) :
    ∃ t : Bands (Fin k), (∀ i, t.b i < 0 ↔ s.b i < 0) ∧
      t.admissible = s.admissible := by
  obtain ⟨m,_,hm⟩ := univ.exists_min_image (fun i => s.b i - s.a i)
    ⟨⟨0,hk⟩,mem_univ _⟩
  let ε := (s.b m - s.a m)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr (s.width m)) (by norm_num)
  have hw (i : Fin k) : s.a i + ε < s.b i - ε := by
    have h : s.b m - s.a m ≤ s.b i - s.a i := hm i (mem_univ _)
    unfold ε
    linarith only [h,s.width m]
  let t : Bands (Fin k) := {
    a := fun i => s.a i + ε
    b := fun i => s.b i - ε
    width := hw
    side := fun i => (s.side i).imp (fun h => by linarith only [h,hε])
      (fun h => by linarith only [h,hε])
    sep := fun {i j} h => by linarith only [order784 s h,hε] }
  have he (i : Fin k) : t.b i < 0 ↔ s.b i < 0 := by
    change s.b i - ε < 0 ↔ _
    rcases s.side i with h|h
    · exact iff_of_true (by linarith only [h,hε]) h
    · exact iff_of_false (by linarith only [h,hε,hw i]) (by linarith only [h,s.width i])
  have hp (i : Fin k) : t.p i = s.p i - ε := by
    simp only [Bands.p,Spacing.Data.p,he]
    split
    · simp only [t]
      ring
    · rfl
  have hq (i : Fin k) : t.q i = s.q i + ε := by
    simp only [Bands.q,Spacing.Data.q,he]
    split
    · simp only [t]
      ring
    · rfl
  refine ⟨t,he,?_⟩
  funext G K L U
  simp [Bands.admissible,Spacing.Data.admissible,hp,hq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.order784
#print axioms Erdos366.Skeleton.Neutral.inward784
