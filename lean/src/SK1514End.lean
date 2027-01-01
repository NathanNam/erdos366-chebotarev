import SK1514Sizes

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


open Module Erdos366.MomentProof Erdos366.RingGate Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.CascadeGate Erdos366.TwoCuts Erdos366.BaseChange
open Global366.GainLink.Packet Erdos366.WidthRange
open scoped NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)


theorem alphabets1514 (hi : Imaginary E) :
    ∃ p : ℕ → ℕ, splitSequence E pr p ∧
    Tendsto (fun G => baseWidth1514 d pr p G / (G:ℝ)^100) atTop (𝓝 1) ∧
    Tendsto (fun G => (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G:ℝ) / batch G)
      atTop (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A) ∧
      ∃ hb : 0 < batch G, entry1514 d pr p G hb := by
  obtain ⟨p,hp,hd,run⟩ := source1514 d pr hi
  obtain ⟨hW,event⟩ := initial1514 d pr p hp
  refine ⟨p,hp,hW,hd,fun A => ?_⟩
  filter_upwards [run A,event] with G h a
  obtain ⟨_,_,_,small,hb,H⟩ := h
  obtain ⟨hx,rd,pos,hv,lin⟩ := a
  refine ⟨small,hb,?_⟩
  intro tg i tree ht lab
  exact wordStarts1513 d _ _ _ _ _ _ hb tg i tree _ _ H ht lab hx lin rd pos hv

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.alphabets1514
