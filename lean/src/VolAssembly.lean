import VolLimit

/-! Each approximating plan uses the same finite profile data. The
determinant term tends to zero if the normalized active matrices tend
entrywise to matrices produced by the volume-preserving operations. -/
namespace Global366.SlotEnergy.Component
open Filter Finset GainLink.Packet Volume
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem zero_sum {I : Type} (s : Finset I) (f : I → ℕ → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ i ∈ s, f i l) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s h

namespace Inputs
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K} (D : Inputs x y P S L n)

abbrev Plans := Plan x y n (counts D.marked) D.scalar

def replaceFlag (F : D.Plans) : Inputs x y P S L n := {D with flag := F}

def Factors (F : ℕ → D.Plans) : Prop :=
  ∀ (g : Aut K) (m : ℕ) (hm : m < D.mesh.N) (k : ℕ), k < D.maxOrder g (D.mesh.z m) →
    ∀ τ : K →ₐ[ℚ] ℂ, Approaches (I := D.Active g (D.mesh.z m) (k+1)) (fun l => (D.replaceFlag (F l)).normCut g
      (D.mesh.z m) (D.left_pos m hm) (k+1) (Nat.succ_pos k) τ)

variable {D} {F : ℕ → D.Plans}

theorem limit_mean (h : D.Factors F) (g : Aut K) (m : ℕ) (hm : m < D.mesh.N)
    (k : ℕ) (hk : k < D.maxOrder g (D.mesh.z m)) :
    Tendsto (fun l => (D.replaceFlag (F l)).logMean g (D.mesh.z m) (D.left_pos m hm)
      (k+1) (Nat.succ_pos k)) atTop (𝓝 0) := by
  have hsum := zero_sum (univ : Finset (K →ₐ[ℚ] ℂ)) (fun τ l => ln (I:=D.Active g (D.mesh.z m) (k+1)) ((D.replaceFlag (F l)).normCut g
    (D.mesh.z m) (D.left_pos m hm) (k+1) (Nat.succ_pos k) τ))
    (fun τ _ => log_limit (I:=D.Active g (D.mesh.z m) (k+1))
      (A:=fun l => (D.replaceFlag (F l)).normCut g (D.mesh.z m) (D.left_pos m hm)
        (k+1) (Nat.succ_pos k) τ) (h g m hm k hk τ))
  have ha := hsum.div_const (Module.finrank ℚ K : ℝ)
  rw [zero_div] at ha
  exact ha

theorem limit_slot (he : Even n) (h : D.Factors F) (g : Aut K) (m : ℕ) (hm : m < D.mesh.N) :
    Tendsto (fun l => (D.replaceFlag (F l)).cost g (D.mesh.z m) -
      GainLink.piece x y n g (D.mesh.z m)) atTop (𝓝 0) := by
  have hsum := zero_sum (range (D.maxOrder g (D.mesh.z m))) (fun k l =>
    (D.replaceFlag (F l)).logMean g (D.mesh.z m) (D.left_pos m hm) (k+1) (Nat.succ_pos k))
    (fun k hk => limit_mean h g m hm k (mem_range.mp hk))
  have heq (l : ℕ) := (D.replaceFlag (F l)).slot_eq he g _ (D.left_pos m hm)
  simp_rw [heq]
  have hs := hsum.neg
  rw [neg_zero] at hs
  exact hs

theorem limit_defect (he : Even n) (h : D.Factors F) :
    Tendsto (fun l => (D.replaceFlag (F l)).defect) atTop (𝓝 0) := by
  unfold defect
  apply zero_sum
  intro g _
  refine zero_sum (range D.mesh.N) (fun m l => ((D.replaceFlag (F l)).cost g (D.mesh.z m) -
    GainLink.piece x y n g (D.mesh.z m)) * (1/D.mesh.z m - 1/D.mesh.z (m+1))) ?_
  intro m hm
  have hslot := limit_slot he h g m (mem_range.mp hm)
  simpa only [zero_mul] using hslot.mul_const (1/D.mesh.z m - 1/D.mesh.z (m+1))

theorem eventually_small (he : Even n) (h : D.Factors F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, |(D.replaceFlag (F l)).defect| < ε :=
  by
    have hz := (limit_defect he h).abs
    rw [abs_zero] at hz
    exact hz.eventually (gt_mem_nhds hε)

end Inputs
end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.Inputs.limit_slot
#print axioms Global366.SlotEnergy.Component.Inputs.limit_defect
#print axioms Global366.SlotEnergy.Component.Inputs.eventually_small
