import SK1495Error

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

open Erdos366.UniformStep
variable {v : FinPlace E} {sys : WindowPrice.System E} {lab : ScaledModel v 0}
  {C : ℝ} {D m s k : ℕ}

def close1495 (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    (G : ℕ) (x y : ℝ) : Prop :=
  ∃ (t : ℕ) (F : ℕ → Erdos366.UniformStep.Stage E G),
    t ≤ G^k ∧ Erdos366.UniformStep.History C D m s t F ∧
    |Erdos366.UniformStep.price lab (F 0) - x| ≤ (G:ℝ)^(-(2:ℝ))/4 ∧
    |Erdos366.UniformStep.price lab (F t) - y| ≤ (G:ℝ)^(-(2:ℝ))/4

omit [IsGalois ℚ E] in
theorem realize1495 (repr : Erdos366.PacketCosts.Represents sys lab)
    (u : Erdos366.ShadowGate.Ready D (Module.finrank ℚ E) G 2)
    {x y : ℝ} {p q : Erdos366.UniformStep.Stage E G}
    (hx : coded1495 sys D p x) (hy : coded1495 sys D q y)
    {t : ℕ} (F : ℕ → Erdos366.UniformStep.Stage E G) (ht : t ≤ G^k)
    (hF : Erdos366.UniformStep.History C D m s t F)
    (h₀ : Erdos366.UniformStep.price lab (F 0) = Erdos366.UniformStep.price lab p)
    (h₁ : Erdos366.UniformStep.price lab (F t) = Erdos366.UniformStep.price lab q) :
    close1495 lab C D m s k G x y := by
  refine ⟨t,F,ht,hF,?_,?_⟩
  · rw [h₀]
    exact err1495 u repr p x hx
  · rw [h₁]
    exact err1495 u repr q y hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.close1495
#print axioms Erdos366.Skeleton.Neutral.realize1495
