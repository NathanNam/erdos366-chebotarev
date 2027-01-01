import SK1748Costs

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

omit [IsGalois ℚ E] in
theorem walk1748 (rep : Represents sys Z) (hc : 1 ≤ C) (A₁ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let Q := schedule1530 d sys p₀ pr cap Z C shape current r t j
      ∀ (l : ℕ) (z : ℝ), z ∈ Set.Icc 0 ((G:ℝ)^250) →
        ∀ (a : Fin Q.p.A) (c : Alphabet d), ∃ i : Fin (G^2),
          let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r i
          ∃ (b : Fin q.p.A) (u : Alphabet d), pieceNet228 d q.p sys pr l z b u ≤
            pieceNet228 d Q.p sys pr l z a c + ((t.length:ℝ)+1) * (5 * (G:ℝ)^(-A₁)) := by
  filter_upwards [rootCost1748 d sys p₀ pr cap Z C shape current rep hc A₁,
    nextCost1748 d sys p₀ pr cap Z C shape current rep hc A₁] with G root step r t
  induction t with
  | nil =>
    intro _ j Q l z hz a c
    refine ⟨j,a,c,?_⟩
    rw [List.length_nil,Nat.cast_zero,zero_add,one_mul]
    exact root r j a c l z hz
  | cons x₀ t ih =>
    intro ht j Q l z hz a c
    obtain ⟨b,u,hnext⟩ := step r t x₀ ht j l z hz a c
    obtain ⟨i,e,d₁,hprev⟩ := ih (by simp only [List.length_cons] at ht; omega) x₀.j l z hz b u
    refine ⟨i,e,d₁,hprev.trans ?_⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul ((t.length:ℝ)+1) 1,one_mul,
      add_comm (((t.length:ℝ)+1) * _),← add_assoc]
    exact add_le_add_left hnext _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.walk1748
