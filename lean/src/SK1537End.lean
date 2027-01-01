import SK1537Install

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
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TwoCuts
open scoped BigOperators NumberField
set_option maxHeartbeats 4900000
set_option maxRecDepth 16500

omit [IsGalois ℚ E]
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.SingleRuns
open Global366.GainLink.Packet
open Module

variable (sys : WindowPrice.System E)
    {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
    {Q : Type} [Finite Q] [AddCommGroup Q]
    (red : Extension (batch G) δ → Q) (code : Q → 𝓞 E) (w : ℝ)

omit [NumberField E] in
theorem recoverVec1537 (z : Extension (batch G) δ) :
    vector (batch G) δ (fun i => coeff1501 δ i z) = z :=
  (coefficientEquiv (Erdos366.MarkerFee.batch_positive G) δ).apply_symm_apply z

theorem unmarkedTap1537 (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    (ho : p.out = rootSector t) (ht : p.tag = tag) (ha : HEq (p.pkt a c) (piece1505 b))
    (hi : Function.Injective code) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (hg : 0 < G)
    (hsize : Real.log (Nat.card Q) = (batch G:ℝ) * finrank ℚ E * w)
    (lower : ∀ Z : ScaledModel sys.v₀ 0, Z.testPrice.SameTaps sys.C →
      ∀ h : ℝ, 0 ≤ h → h ≤ (G:ℝ)^300 →
      Asymptotic.const Z.U ((batch G:ℝ) * (rootSector t).mass *
        (h * finrank ℚ E * w - (G:ℝ)^(-1:ℝ))) ≤
        Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual Z b.B b.body)
          (fun _ y => red (b.out y)) h) :
    let q := fun x => red (vector (batch G) δ x)
    sys.C.cost (tapped d p a c) + p.out.mass * (G:ℝ)^250 * Real.log (Nat.card Q) -
      (batch G:ℝ) * p.out.mass * ((G:ℝ)^(-1:ℝ) + (G:ℝ)^(-2:ℝ)/4) ≤
      sys.C.cost (tapped d p a c + Test.tap (tap266 d p a c q code) ((G:ℝ)^250)) := by
  intro q
  have hG : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have htop : (G:ℝ)^250 ≤ (G:ℝ)^300 := pow_le_pow_right₀ hG (by decide)
  let w₀ := (batch G:ℝ) * (rootSector t).mass *
    ((G:ℝ)^250 * finrank ℚ E * w - (G:ℝ)^(-1:ℝ))
  have hq (y : b.Y) : q (fun i => coeff1501 δ i (b.out y)) = red (b.out y) :=
    congrArg red (recoverVec1537 (b.out y))
  have h := installed1537 d sys b q code ((G:ℝ)^250) w₀ p a c ho ht ha hi (by
    intro Z hZ
    simp only [hq]
    exact lower Z hZ _ (by positivity) htop)
  have fee : phase1503 E t G ≤
      (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-2:ℝ) / 4 :=
    Erdos366.TwoCuts.tree_bound finrank_pos ready hd hj (Erdos366.PacketFamily.coord_card E G)
  refine le_trans ?_ h
  rw [hsize,show p.out.mass = (rootSector t).mass from congrArg Sector.mass ho]
  unfold w₀
  linarith only [fee]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recoverVec1537
#print axioms Erdos366.Skeleton.Neutral.unmarkedTap1537
