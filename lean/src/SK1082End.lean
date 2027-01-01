import SK1081End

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


open Real PowerPrice
set_option maxHeartbeats 900000

theorem mass1082 {L t S N F l : ℝ} (hS : 0 < S)
    (hg : 0 ≤ shift1081 t S N F) (hq : 1 < factor1081 L S) (hl : 0 < l) (ω : ℝ) :
    (S^2 - -shift1081 t S N F)*ω / score1081 L t S N F l = factor1081 L S * (ω/l) := by
  have hh : 0 < S^2 + shift1081 t S N F := by positivity
  have hq' := zero_lt_one.trans hq
  rw [sub_neg_eq_add,score1081]
  field_simp

def cost1082 (L p α S : ℝ) :=
  PowerPrice.G (p * exp (-2*α)) (0,factor1081 L S * p)

theorem tend1082 (L α : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (cost1082 L p α) atTop (𝓝 (p * lossRate α)) := by
  have h : Tendsto (factor1081 L) atTop (𝓝 1) := by
    change Tendsto (fun S : ℝ => 1+(2*L+1)/S) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=2*L+1)).div_atTop tendsto_id : Tendsto (fun S : ℝ => (2*L+1)/S) atTop _)
  have hq : Tendsto (fun S => ((0:ℝ),factor1081 L S*p)) atTop (𝓝 (0,p)) := by
    simpa using (tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds (h.mul_const p)
  have hc := (G_continuousAt (p * exp (-2*α)) hp).tendsto.comp hq
  rw [G_limit hp α] at hc
  exact hc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mass1082
#print axioms Erdos366.Skeleton.Neutral.cost1082
#print axioms Erdos366.Skeleton.Neutral.tend1082
