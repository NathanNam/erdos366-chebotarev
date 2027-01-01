import CorrModLimit
import CorrTotal
import CorrBound

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

def Controlled (M : ℕ) (X : Profile ℕ) :=
  ∀ a ∈ Ico 1 M, SmallAt X a ∧ Variation X a

variable {X Y : Profile ℕ}

theorem avg_tendsto {g : ℕ → ℝ} (f : ℝ → ℕ → ℝ)
    (h : ∀ a ∈ Ico 1 M, Tendsto (fun R => f R a) atTop (𝓝 (g a))) :
    Tendsto (fun R => avg M (f R)) atTop (𝓝 (avg M g)) :=
  (tendsto_finsetSum (Ico 1 M) h).div_const _

theorem zeroCov_limit (hx : Controlled M X) (hy : Controlled M Y) (hc : CommonCuts M X Y) :
    Tendsto (fun R => zeroCov M (trim R X) (trim R Y)) atTop (𝓝 (zeroCov M X Y)) := by
  have h (a : ℕ) (ha : a ∈ Ico 1 M) (b : ℕ) (hb : b ∈ Ico 1 M) :=
    physical_tendsto (hx a ha).1 (hy b hb).1 ha hb hc zero_lt_one
  unfold zeroCov
  apply Tendsto.const_mul
  apply Tendsto.sub
  · exact avg_tendsto _ (fun a ha => h a ha a ha)
  · exact avg_tendsto _ (fun a ha => avg_tendsto _ (h a ha))

theorem physicalArch_limit (hx : Controlled M X) (hy : Controlled M Y) (hc : CommonCuts M X Y) :
    Tendsto (fun R => physicalArch M (trim R X) (trim R Y)) atTop (𝓝 (physicalArch M X Y)) := by
  unfold physicalArch
  apply avg_tendsto
  intro a ha
  have hb : M-a ∈ Ico 1 M := by
    rw [mem_Ico] at ha ⊢
    omega
  have X₁ := (hx a ha).1
  have X₂ := (hx (M-a) hb).1
  have Y₁ := (hy a ha).1
  have r := reg_limit X₁ Y₁ ha ha hc (variation_modulus X₁ Y₁ ha ha hc (hy a ha).2)
  have s := reg_limit Y₁ X₁ ha ha hc.swap (variation_modulus Y₁ X₁ ha ha hc.swap (hx a ha).2)
  have i := physical_tendsto X₁ Y₁ ha ha hc zero_lt_one
  have u := ref_limit X₂ Y₁ hb ha hc
  have v := ref_limit Y₁ X₂ ha hb hc.swap
  exact (((r.add s).div_const 2).sub (i.const_mul
    (Real.eulerMascheroniConstant+Real.log (2*Real.pi)))).sub ((u.add v).div_const 2)

theorem total_limit (hx : Controlled M X) (hy : Controlled M Y) (hc : CommonCuts M X Y) :
    Tendsto (fun R => totalArch M (trim R X) (trim R Y)) atTop (𝓝 (totalArch M X Y)) :=
  ((physicalArch_limit hx hy hc).div_const 2).add (zeroCov_limit hx hy hc)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms avg_tendsto
#print axioms zeroCov_limit
#print axioms physicalArch_limit
#print axioms total_limit
