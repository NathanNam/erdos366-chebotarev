import SK950End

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


open Finset Real
variable {N : ℕ}
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000

theorem segment951 (p q : Fin (N+1) → ℝ)
    (h : ∀ j : Fin N, p j.succ ≤ q j.castSucc) (j : Fin (N+1)) :
    ∑ k ∈ Iic j, (p k - q k) ≤ p 0 - q j := by
  induction j using Fin.induction with
  | zero =>
    have he : Iic (0 : Fin (N+1)) = {0} := by ext k; simp
    rw [he,sum_singleton]
  | succ j ih =>
    have he : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext k
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have hn : j.succ ∉ Iic j.castSucc := by rw [mem_Iic,Fin.le_def,Fin.val_succ,Fin.val_castSucc]; omega
    rw [he,sum_insert hn]
    linarith only [ih,h j]

theorem cut951 (l : Fin (N+1) → ℝ) (hl : StrictMono l) (r : ℝ)
    (j : Fin (N+1)) (hj : l j < r)
    (ht : ∀ k, l k < r → k ≤ j) (p q : Fin (N+1) → ℝ)
    (h : ∀ k : Fin N, p k.succ ≤ q k.castSucc) :
    ∑ k, (if l k < r then p k-q k else 0) ≤ p 0 - q j := by
  rw [← sum_filter]
  have he : univ.filter (fun k => l k < r) = Iic j := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_Iic]
    exact ⟨ht k,fun hk => (hl.monotone hk).trans_lt hj⟩
  rw [he]
  exact segment951 p q h j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.segment951
#print axioms Erdos366.Skeleton.Neutral.cut951
