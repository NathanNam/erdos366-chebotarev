import SK185Layer
import SK185Growth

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

open Global366.RealLocal Global366.GainLink

omit [Fintype B] in
theorem weaken185 {M : Matrix (Fin N) B (𝓞 E)} {X Y : ℝ}
    (h : boundedEntries M X) (hle : X ≤ Y) : boundedEntries M Y :=
  fun i j σ => (h i j σ).trans hle

theorem actualBasis185 {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
    {n : ℕ} {x y : E} (d : Presentation x y P S L n) : forPresentation d := by
  let m := Fintype.card (Letters (Padded d) (Coord n S))
  intro C H h hC ha hh
  filter_upwards [growth185 E (lastPower185 d m) m C hC] with G hG
  obtain ⟨X,hx,hm,h₁,h₂,h₃,hs⟩ := hG
  intro p hp _ hbig M _ hM q hq R U _ _ hR hU full g _ _ u _ a _ _
  exact layer185 d hx hm (hs p hp hbig) M R U (weaken185 hM h₁)
    (weaken185 hR h₂) (weaken185 hU h₃) q (fun j => (hq.2 j).1) full g u a H h ha hh

/-- The exact original statement, including safe coefficients for
the second elimination after deletion and every column order. -/
theorem jet185 : jetObligation := by
  intro K _ _ _ _ x y _ n _ _ P S L _ _ _ d _
  exact actualBasis185 d

example : Erdos366.Skeleton.BasisUse.jetObligation := jet185

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weaken185
#print axioms Erdos366.Skeleton.Neutral.actualBasis185
#print axioms Erdos366.Skeleton.Neutral.jet185
