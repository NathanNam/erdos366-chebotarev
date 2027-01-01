import SK244End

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


/-- Strict room at sample energy zero is an open condition on the
complex multiplier. The denominator stays positive in the same set. -/
theorem intercept253 {m n h y : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hy : 1 ≤ y) :
    let δ := (m+n)/(2*y)
    let H := h + δ
    let R := H + m + n
    let A := R/(H+m)
    let B := R/(H+n)
    let d := H*R/((H+m)*(H+n))
    let b := m*n/((H+m)*(H+n))
    let Q := fun w : ℂ => ((m*A+n*B)*(1/y^2)+h*d)/(1-b*‖w‖^2)
    let bill := fun u : ℝ => u/2 - (h+m+n)/2 + rawBetween (h,h+m) (-n,0)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2
    let cap := fun s : ℝ => (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((s+1)/y^2 - 1)
    ∀ᶠ w : ℂ in 𝓝 1, b*‖w‖^2 < 1 ∧ bill (Q w) < cap 0 := by
  intro δ H R A B d b Q bill cap
  have hd : 0 < δ := div_pos (add_pos hm hn) (by linarith)
  obtain ⟨hd₀,_,he,_⟩ := balance241 hm hn hh hd
  have hb : 0 < 1-b := he.symm ▸ hd₀
  have h1 : b * ‖(1:ℂ)‖^2 < 1 := by simpa using sub_pos.mp hb
  have h2 : bill (Q 1) < cap 0 := by
    apply bill244 hm hn hh hy (s := 0)
    simp [Q,b,A,B,d,R,H,δ]
  have hf : ContinuousAt (fun w : ℂ => b*‖w‖^2) 1 := by fun_prop
  have hq : ContinuousAt Q 1 :=
    continuousAt_const.div (continuousAt_const.sub hf) (sub_pos.mpr h1).ne'
  have hc : ContinuousAt bill (Q 1) := by unfold bill; fun_prop
  exact (hf.eventually (gt_mem_nhds h1)).and
    ((hc.comp hq).eventually (gt_mem_nhds h2))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.intercept253
