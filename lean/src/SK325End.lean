import SK319End
import SK169End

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

/-- The cutoff fixes every scalar order. Choose the flag afterwards
and retain that specific presentation through the budget estimate. -/
theorem fixed325 (D : Inputs x y P S L n)
    (hn : 0 < n) (he : Even n)
    (ha : 0 ≤ A) (hh : 1 ≤ H) (hη : 0 < η)
    (hg : growthCut A H m (η/2) ≤ (n:ℝ))
    (h : Component.Splice.Cross.Tail.AtCost D C B W A H m j M k η)
    (hbnd : Component.stage C B W j M k n η ≤ 0.027165/6) :
    ∃ J : D.Plans, (D.replaceFlag J).build.Regular ∧
      (D.replaceFlag J).build.WithinBudget := by
  obtain ⟨⟨F,X,hc,hd,hX,hb,h₀⟩,hr,h₁,h₂,h₃⟩ := h
  have hpos : 0 < cubic E n := by
    have hf : 0 < Module.finrank ℚ E := Module.finrank_pos
    unfold cubic
    positivity
  have hε : 0 < η/4 * cubic E n := mul_pos (by positivity) hpos
  have hf := Inputs.factor_of_ideal (D:=D) (F:=F) (X:=X) hc hd hX hb
  have hsmall := Inputs.eventually_small he hf hε
  have hnorm := Inputs.eventually_HS (D:=D) (F:=F) (X:=X) hX h₀
  obtain ⟨r,hs,hnorm'⟩ := (hsmall.and hnorm).exists
  obtain ⟨hdisp,hres,harch⟩ :=
    fixed_energy D (F r) (Module.finrank ℚ E) (fieldDisc E) (target E n)
  let D' := D.replaceFlag (F r)
  refine ⟨F r,D'.regular,?_⟩
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := HS_metric D'.build ha hh (half_pos hη) hx hg hnorm' hr
    (metricInfinity x y n (fun _ _ _ => 0))
  rw [show useHS D'.build = D'.build from rfl] at hu
  have hm := add_defect (hdisp.le.trans h₁) hs
  rw [D'.defect_eq] at hu
  have hJ : (0.027165/6)*cubic E n ≤ 0.027165*(Module.finrank ℚ E*Orders.J n) := by
    unfold cubic Orders.J
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ha' := (mul_le_mul_of_nonneg_right hbnd hpos.le).trans hJ
  have hR := hres.le.trans h₂
  have hA := harch.le.trans h₃
  unfold Component.stage at ha'
  unfold residueRate at hR
  unfold archRate at hA
  change errors D'.build.data x y n ≤ _
  unfold errors
  linarith only [ha',hu,hm,hR,hA]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed325
