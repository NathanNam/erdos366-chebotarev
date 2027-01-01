import SK357Panel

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
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1600000
variable {j l h : ℕ}

theorem center369 (p : Spec) (he : Even n) :
    Global366.Orders.offset n p.a p.t + p.a*(n/2) = p.base n := by
  have ht := p.ha.trans p.hb
  have hn : 2*(n/2) = n := by obtain ⟨m,hm⟩ := he; omega
  unfold Global366.Orders.offset Spec.base
  rw [mul_comm p.a,← Nat.mul_add,Nat.sub_add_cancel ht,
      ← mul_assoc,mul_comm (n/2) 2,hn]

theorem upper369 (p : Spec) (he : Even n) (hp : p.a = p.b)
    (i : Fin (n+1)) (l : ℕ) :
    (i.val ≤ n/2 + l → p.goal n i ≤ p.ceiling n l) ∧
    (n/2 + l ≤ i.val → p.ceiling n l ≤ p.goal n i) := by
  have h := center369 p he
  unfold Spec.goal Global366.Orders.order Spec.ceiling
  rw [← hp]
  constructor <;> intro h₀ <;>
    have h₁ := Nat.mul_le_mul_left p.a h₀ <;>
    rw [Nat.mul_add] at h₁ <;> omega

theorem lower369 (p : Spec) (he : Even n) (hp : p.a = p.b)
    (i : Fin (n+1)) (l : ℕ) :
    (n/2 ≤ i.val + l → p.bottom n l ≤ p.goal n i) ∧
    (i.val + l ≤ n/2 → p.goal n i ≤ p.bottom n l) := by
  have h := center369 p he
  unfold Spec.goal Global366.Orders.order Spec.bottom
  rw [← hp]
  constructor <;> intro h₀ <;>
    have h₁ := Nat.mul_le_mul_left p.a h₀ <;>
    rw [Nat.mul_add] at h₁ <;> omega


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.center369
#print axioms Erdos366.Skeleton.Neutral.upper369
#print axioms Erdos366.Skeleton.Neutral.lower369
