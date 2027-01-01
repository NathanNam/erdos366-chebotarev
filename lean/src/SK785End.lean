import SK784End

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
variable {k : ℕ} (s : Spacing.Data k) (t : Bands (Fin k))
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def debit785 :=
  (∑ i, (s.b i * Real.log (t.F i) - s.a i * Real.log (t.Frev i)))/2

theorem metric785 (hk : 0 < k) (he : ∀ i, t.b i < 0 ↔ s.b i < 0)
    (hm : ∀ i, t.m i = s.m i) :
    ∃ G K L U : Matrix (Fin k) (Fin k) ℝ,
      s.admissible G K L U ∧ s.quad G K ∧ s.cost L U = debit785 s t ∧ G.trace ≤ t.cap := by
  obtain ⟨b,hb,had⟩ := inward784 s hk
  have hf (i : Fin k) : 0 < t.Frev i := by
    rw [← t.reflect_F]
    exact t.reflect.F_pos _
  have hR (i : Fin k) : 0 < t.R i i := by rw [t.R_diag]; exact Real.sqrt_pos.mpr (t.F_pos i)
  have hS (i : Fin k) : t.S i i = Real.sqrt (t.Frev i) := by
    rw [← t.reflect_F]
    exact t.reflect.R_diag _
  have hSpos (i : Fin k) : 0 < t.S i i := (hS i).symm ▸ Real.sqrt_pos.mpr (hf i)
  have hl (i j : Fin k) (h : i < j) : t.S i j = 0 :=
    t.reflect.R_zero (i:=OrderDual.toDual i) (j:=OrderDual.toDual j) h
  obtain ⟨L,U,hA,h₁,h₂⟩ := b.blocks t.R t.S (fun _ _ h => t.R_zero h)
    hl hR hSpos t.reflect_gram
  simp only [hS,t.R_diag,hb] at h₁ h₂
  rw [had] at hA
  refine ⟨_,_,L,U,hA,?_,?_,?_⟩
  · have hq := t.split_quad _ t.gram_one
    simp only [Bands.quad,Bands.x,Bands.r,hm,he] at hq
    simpa only [Spacing.Data.quad,Spacing.Data.x,Spacing.Data.r,Bands.Gsplit,Bands.Ksplit,hb]
      using hq
  · rw [Spacing.Data.cost,debit785,sum_div]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : s.b i < 0 <;>
      simp only [Spacing.Data.p,Spacing.Data.q,h₁ i,h₂ i,hi,ite_true,ite_false,Real.log_inv,
        Real.log_sqrt (t.F_pos i).le,Real.log_sqrt (hf i).le] <;> ring
  · have ht : (b.Gsplit (t.Rᵀ * t.R)).trace = (t.Rᵀ * t.R).trace := by
      simp [Bands.Gsplit, Matrix.trace]
    rw [ht]
    exact t.trace_cap

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit785
#print axioms Erdos366.Skeleton.Neutral.metric785
