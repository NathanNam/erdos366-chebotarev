import SK1158Bill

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


open Finset WindowPrice Real
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [NumberField K] {c u : ℝ} {q : FinPlace K → ℝ}
  (V : Finset (FinPlace K)) (C : ℝ) (W D : FinPlace K → ℝ)

/-- Exact excess, with the original signs, before taking any limits. -/
theorem excess1161 (β c u : ℝ) (q : FinPlace K → ℝ) :
    bill1157 V C W D c q u - β =
      ((∑ v ∈ V, v.place.weight * (C - W v)) - β) +
      (u - ∑ v ∈ V, v.place.weight * (c - q v)) +
      ∑ v ∈ V, v.place.weight * max 0 ((c - q v) - (C - W v + D v)) := by
  have hh (v : FinPlace K) : v.place.weight * max 0 (C-W v+D v-(c-q v)) =
      v.place.weight * (C-W v) + v.place.weight * D v - v.place.weight * (c-q v) +
        v.place.weight * max 0 ((c-q v)-(C-W v+D v)) := by
    rcases le_total (c-q v) (C-W v+D v) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
      ring
    rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    ring
  simp only [bill1157,hh,sum_add_distrib,sum_sub_distrib]
  ring

theorem floor1161 {p : PairData181} {κ : ℝ} (hk : 0 < κ)
    (h : mixture1158 p κ c q u) :
    (∑ v ∈ V, v.place.weight * (C-W v)) ≤ bill1157 V C W D c q u := by
  apply sub_nonneg.mp
  rw [excess1161,sub_self,zero_add]
  exact add_nonneg (sub_nonneg.mpr (sumCharge1158 p κ hk h V))
    (sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le (le_max_left ..))

/-- Only the positive weight varies. The sample and its scale are fixed. -/
theorem shrink1161 (h : ∀ v ∈ V, W v ≤ C + D v)
    (c : ℝ) (q : FinPlace K → ℝ) (u : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ bill1157 V C W D (t*c) (fun v => t*q v) (t*u) ≤
      (∑ v ∈ V, v.place.weight * (C - W v)) + ε := by
  let f := fun t : ℝ => bill1157 V C W D (t*c) (fun v => t*q v) (t*u)
  have hc : Continuous f := by unfold f bill1157; fun_prop
  have e : f 0 = ∑ v ∈ V, v.place.weight * (C - W v) := by
    unfold f bill1157
    simp only [zero_mul,sub_zero,sub_self]
    have hm (v) (hv : v ∈ V) : v.place.weight * max 0 (C-W v+D v) =
        v.place.weight * (C-W v) + v.place.weight * D v := by
      rw [max_eq_right (by linarith only [h v hv]),mul_add]
    rw [sum_congr rfl hm,sum_add_distrib]
    ring
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := hc.continuousWithinAt
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,ht₁⟩ := (pos.and (ht.eventually
    (gt_mem_nhds (lt_add_of_pos_right (f 0) he)))).exists
  exact ⟨t,ht₀,by rw [← e]; exact ht₁.le⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.excess1161
#print axioms Erdos366.Skeleton.Neutral.floor1161
#print axioms Erdos366.Skeleton.Neutral.shrink1161
