import SK1546Joint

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.QuotientTerm Erdos366.MixedGate Erdos366.TapPrice
open Erdos366.RawPacket Erdos366.RemovalGate
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open scoped BigOperators NumberField
set_option maxHeartbeats 5400000
set_option maxRecDepth 17500

omit [IsGalois ℚ E]
open Global366.GainLink.Packet

variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    {v : FinPlace E} (Z : ScaledModel v 0) (h : ℝ)
open Erdos366.SingleRuns Module
variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)

theorem terminalPiece1546 (ho : p.out = rootSector t) (ht : p.tag = tag)
    (ha : HEq (p.pkt a c) (piece1505 b))
    (ord : Ordered I t) (lab : labels tag t) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (D₀ ε : ℝ) (hh : h ∈ Set.Icc 0 ((G:ℝ)^250))
    (he : vectorCost267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
      p.out.mass * (Module.finrank ℚ E * residual267 d p a c D₀ + ε))) :
    pieceNet228 d p sys pr l h a c ≤ h * chargeWidth228 d p pr l D₀ a c +
      (h * ε + (G:ℝ)^(-2:ℝ)/4) := by
  have htop : h ≤ (G:ℝ)^300 := by
    rcases G.eq_zero_or_pos with g|g
    · simpa only [g,Nat.cast_zero,zero_pow (by decide : 250 ≠ 0),zero_pow (by decide : 300 ≠ 0)]
        using hh.2
    · exact hh.2.trans (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_of_lt g : 1 ≤ (G:ℝ)) (by decide))
  have bound := turn1546 d p a c h sys pr l (e := phase1503 E t G) (by
    intro Z₀
    have m := markers267 d p a c Z₀ htop
    have f := vector267 d p a c Z₀ hh.1
    rw [leafTap1546] at m f
    exact joint1546 b Z₀ (p.pkt a c) ho ht ha ord lab h hh.1 htop
      _ _ _ m (prefix267 d p a c Z₀ (modulusPositive pr l).ne' hh.2) f (outTap1546 d p a c Z₀ h))
  have fee : phase1503 E t G ≤
      (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-2:ℝ) / 4 :=
    Erdos366.TwoCuts.tree_bound finrank_pos ready hd hj (Erdos366.PacketFamily.coord_card E G)
  rw [← ho] at fee
  rw [pieceNet228,bill228,div_le_iff₀ (mul_pos (batch_pos G) p.out.mass_pos),
      localCap228,cap267,cap267]
  change _ ≤ (h * ((Module.finrank ℚ E:ℝ) * (residual267 d p a c D₀ -
      Real.log (modulus pr l))) + (h * ε + (G:ℝ)^(-2:ℝ)/4)) * _
  have h' := mul_le_mul_of_nonneg_right he hh.1
  unfold allLength267 at bound h'
  linarith only [bound,h',fee]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.terminalPiece1546
