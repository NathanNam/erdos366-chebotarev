import SK185Box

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset
variable (h : Fin N → ℝ) (w : ℝ)

omit [NumberField E] in
theorem supported185 (c : Fin N → E) :
    c ∈ Submodule.span E {v | ∃ i, v = Erdos366.Skeleton.Depths.row E i ∧ w ≤ h i} ↔
    ∀ j, h j < w → c j = 0 := by
  constructor
  · intro hm j hj
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl,hi⟩ := hz
      have hne : i ≠ j := fun hij => hj.not_ge (hij ▸ hi)
      simp [Erdos366.Skeleton.Depths.row,hne]
    | zero => rfl
    | add x y _ _ h₁ h₂ => simp [h₁,h₂]
    | smul x y _ h₁ => simp [h₁]
  intro hz
  have he : (∑ j, c j • Erdos366.Skeleton.Depths.row E j) = c := by
    funext j
    simp [Finset.sum_apply,Erdos366.Skeleton.Depths.row]
  rw [← he]
  apply Submodule.sum_mem
  intro j _
  rcases lt_or_ge (h j) w with hj|hj
  · rw [hz j hj,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl,hj⟩)

omit [NumberField E] in
theorem extract185 (V : Submodule E (Fin N → E)) {H : ℝ} (hw : w ≤ H)
    {i : Fin N} (hg : h i < w) (v : Fin N → E) (hv : v ∈ forward V H h w)
    (hf : Erdos366.Skeleton.Depths.first v i) :
    ∃ z ∈ V, (∀ j, j < i ∧ h j < w → z j = 0) ∧ z i ≠ 0 := by
  rw [step179 V H h hw] at hv
  obtain ⟨z,hz,c,hc,rfl⟩ := Submodule.mem_sup.mp hv
  have hs := (supported185 h w c).mp hc
  refine ⟨z,hz,fun j hj => ?_,?_⟩
  · simpa only [Pi.add_apply,hs j hj.2,add_zero] using hf.2 j hj.1
  · simpa only [Pi.add_apply,hs i hg,add_zero] using hf.1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supported185
#print axioms Erdos366.Skeleton.Neutral.extract185
