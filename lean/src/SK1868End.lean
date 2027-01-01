import SK1865End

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


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile
attribute [local instance] additive1501 scalar1501
open Global366.GainLink.Packet

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (Q : Schedule1497Wide d p₀ cap G W)
  (A : ∀ t j, Fin (Q t j).p.A → Alphabet d → Cell1504 G δ tag I tree)
  (pr : Finset Nat.Primes) (C : ℝ) (m s k : ℕ)

omit [IsGalois ℚ E]
theorem steps1868 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    (ready : accurate1840 Z C D m s k G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (a : ∀ (i : Move1493Wide d G cap) t (hx : (i::t).length < G) j,
      aligned1864 d p₀ t i (Q t i.j) (Q (i::t) j) (A t i.j) (A (i::t) j) pr C m s k hx) :
    let R := primed1507Wide d p₀ Q A
    let F := offers1497Wide d p₀ pr cap R
    ∀ (i : Move1493Wide d G cap) (t : List (Move1493Wide d G cap)),
      (i::t).length < G → ∀ j : Fin (G^2),
      score1493 d sys p₀ pr (F t i.j) i.M i.h ≤
        basal1493 d sys p₀ pr (F (i::t) j) + error1493 d G := by
  intro R F i t ht' j
  have hg : 0 < G := by omega
  have hr : rotated1493 d p₀ pr (F t i.j) (F (i::t) j) i.M i.h :=
    stepRotation1497Wide d p₀ pr t i ht' (R t i.j) (R (i::t) j)
  have hn := exchange1865 d p₀ t i (Q t i.j) (Q (i::t) j) (A t i.j) (A (i::t) j)
    pr C m s k repr ready ht lab hd centered hp hG ht' (a i t ht' j)
  let b := net1493 d sys p₀ pr (F (i::t) j) (reserveRows187 d) 0
  have he : prefixMean G (fun l => b l + error1493 d G) =
      basal1493 d sys p₀ pr (F (i::t) j) + error1493 d G :=
    (levelMeanAdd187 G b (fun _ => error1493 d G)).trans
      (congrArg (prefixMean G b + ·) (levelMeanConst187 hg _))
  refine le_trans ?_ he.le
  apply levelMeanMono187
  intro l
  dsimp only [b,net1493]
  rw [rotate1493 d p₀ pr _ _ i.M i.h hr (l.val+1)]
  exact (sub_le_sub (hn (l.val+1)) le_rfl).trans_eq (by rw [add_sub_right_comm]; rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.steps1868
