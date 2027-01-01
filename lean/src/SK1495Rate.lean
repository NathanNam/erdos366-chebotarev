import SK1495Link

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

theorem margins1495 {x y a b g : ℝ} (hg : 2 ≤ g)
    (ha : |a-x| ≤ g^(-(2:ℝ))/4) (hb : |b-y| ≤ g^(-(2:ℝ))/4)
    (ht : a ≤ b + 9/(2*g^(2:ℝ))) : x ≤ y + 9/(2*g) := by
  have hp : 0 < g := by linarith only [hg]
  rw [Real.rpow_neg hp.le,Real.rpow_two] at ha hb
  rw [Real.rpow_two] at ht
  have h : 9/(2*g^2) + 2*((g^2)⁻¹/4) ≤ 9/(2*g) := by
    field_simp
    linarith only [hg]
  linarith only [h,ht,(abs_le.mp ha).1,(abs_le.mp hb).2]

omit [IsGalois ℚ E] in
theorem rate1495 (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C)
    (D m s k : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ x y : ℝ,
      close1495 lab C D m s k g x y → x ≤ y + 9/(2*(g:ℝ)) := by
  filter_upwards [uniform_level repr hc D m s k 2, eventually_ge_atTop 2] with g hg hp a b h
  obtain ⟨t,F,ht,hF,ha,hb⟩ := h
  exact margins1495 (by exact_mod_cast hp) ha hb (hg _ ht _ hF).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.margins1495
#print axioms Erdos366.Skeleton.Neutral.rate1495
