import SK346End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SymStep Global366.RealLocal
variable {C B W A H η : ℝ} {m j M k : ℕ}
set_option maxHeartbeats 2400000

def fit348 (D : Inputs x y P S L n) (H : ℝ) (m : ℕ) (η : ℝ) : Prop :=
  D.defect ≤ η/4 * cubic E n ∧ ∀ τ, D.HS2 τ ≤ (H * (n:ℝ)^m)^2

omit [IsGalois ℚ E] in
theorem fromLimit348 (D : Inputs x y P S L n) (hn : 0 < n) (he : Even n)
    (hη : 0 < η) (h : Approximable D H m) :
    ∃ f : D.Plans, fit348 (D.replaceFlag f) H m η := by
  obtain ⟨F,X,hc,hd,hX,hb,h₀⟩ := h
  have hpos : 0 < cubic E n := by
    have hf : 0 < Module.finrank ℚ E := Module.finrank_pos
    unfold cubic
    positivity
  have hε : 0 < η/4 * cubic E n := mul_pos (by positivity) hpos
  have hf := Inputs.factor_of_ideal (D:=D) (F:=F) (X:=X) hc hd hX hb
  have hsmall := Inputs.eventually_small he hf hε
  have hnorm := Inputs.eventually_HS (D:=D) (F:=F) (X:=X) hX h₀
  obtain ⟨r,hs,hnorm'⟩ := (hsmall.and hnorm).exists
  exact ⟨F r,(le_abs_self _).trans hs.le,hnorm'⟩

theorem budget348 (D : Inputs x y P S L n)
    (hn : 0 < n) (ha : 0 ≤ A) (hh : 1 ≤ H) (hη : 0 < η)
    (hg : growthCut A H m (η/2) ≤ (n:ℝ))
    (h : fit348 D H m η)
    (hr : (∑ i, R (counts D.marked i)) ≤ A * Module.finrank ℚ E * (n:ℝ)^2)
    (h₁ : dispersion D.build.data (Module.finrank ℚ E) (fieldDisc E) ≤ (W/n + η/4) * cubic E n)
    (h₂ : residue D.build.data (Module.finrank ℚ E) (fieldDisc E) ≤ (residueRate B j k n + η) * cubic E n)
    (h₃ : archError D.build.data (target E n) ≤ (archRate C j M n + η) * cubic E n)
    (hbnd : Component.stage C B W j M k n η ≤ 0.027165/6) :
    D.build.WithinBudget := by
  have hpos : 0 < cubic E n := by
    have hf : 0 < Module.finrank ℚ E := Module.finrank_pos
    unfold cubic
    positivity
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := HS_metric D.build ha hh (half_pos hη) hx hg h.2 hr
    (metricInfinity x y n (fun _ _ _ => 0))
  rw [show useHS D.build = D.build from rfl,D.defect_eq] at hu
  have hJ : (0.027165/6)*cubic E n ≤ 0.027165*(Module.finrank ℚ E*Orders.J n) := by
    unfold cubic Orders.J
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ha' := (mul_le_mul_of_nonneg_right hbnd hpos.le).trans hJ
  unfold Component.stage at ha'
  unfold residueRate at h₂
  unfold archRate at h₃
  change errors D.build.data x y n ≤ _
  unfold errors
  linarith only [ha',hu,h.1,h₁,h₂,h₃]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fit348
#print axioms Erdos366.Skeleton.Neutral.fromLimit348
#print axioms Erdos366.Skeleton.Neutral.budget348
