import SK1541Volume
import SK1536End
import SK1537End
import SK1540End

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
open Erdos366.AgreeGate
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000

omit [IsGalois ℚ E] in
theorem rawIdentity1541 (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (j : Fin (G^2)) (j₀ : Fin G) (hz : j₀.val = 0) :
    let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
    q.p.out = rootSector r.tree ∧ q.p.tag = r.tag ∧
    ∀ (a : Fin q.p.A) (c : Alphabet d),
      let i := reserveIndex1513 d (put1509 j₀.val (q.word a) c)
      now d q.p c = ∅ ∧ q.p.old a = ∅ ∧
      HEq (q.p.pkt a c) (piece1505 (r.start i)) := by
  intro q
  refine ⟨rfl,rfl,?_⟩
  intro a c i
  let p := pre1540 d sys p₀ pr cap Z C shape current r [] j
  refine ⟨unlabelled1540 d p₀ p c,rfl,?_⟩
  have hi : i = reserveIndex1513 d (word1509Wide d p₀ [] p (a,c)) := by
    dsimp only [i]
    rw [hz]
    rfl
  rw [hi]
  exact heq_of_eq (congrArg (fun b => piece1505 b)
    (pack1505 (r.start (reserveIndex1513 d (word1509Wide d p₀ [] p (a,c))))))

omit [IsGalois ℚ E] in
theorem rawNet1541 (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      ∀ (a : Fin q.p.A) (c : Alphabet d) (l : ℕ), l ≤ G^40 → ∀ z : ℝ, z ≤ (G:ℝ)^250 →
        z * chargeWidth228 d q.p pr l (reserveDepth d p₀ G) a c -
          ((G:ℝ)^(-1:ℝ) + (G:ℝ)^(-2:ℝ)/4) ≤ pieceNet228 d q.p sys pr l z a c := by
  filter_upwards [rawSaturation1536 d sys p₀ pr cap Z C shape current hp,
    transferBounds1534 d pr p₀ hp,unmarked1535 d sys pr p₀ hp,
    eventually_gt_atTop 0] with G raw transfer paid hg r j
  intro q a c l hl z hz
  let j₀ : Fin G := ⟨0,hg⟩
  let i := reserveIndex1513 d (put1509 j₀.val (q.word a) c)
  let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
  let d₀ := denom1514 d
  let H := sourceH (primes1514 pr) (p₀ G) d₀ (Erdos366.WidthRange.x d₀ (p₀ G) G)
    (Erdos366.WidthRange.y d₀ G) i.val
  let A := Erdos366.RingGate.actual s r.hb r.δ r.hδ
  let m := Erdos366.BatchGate.lengths s H (p₀ G) (batch G) (Erdos366.LeafScale.digits (finrank ℚ E) d₀ G)
  let w := q.p.width a + if c ∈ zone1497 d then -reserveDepth d p₀ G else 0
  obtain ⟨ho,ht,match₀⟩ := rawIdentity1541 d sys p₀ pr cap Z C shape current r j j₀ rfl
  obtain ⟨hn,hprev,ha⟩ := match₀ a c
  obtain ⟨_,_,hp',split,out,_,hx,_⟩ := transfer
  have vol := wideVolume1541 d pr p₀ hp' out split hx r.hb r.δ r.hδ [] q a j₀ c
  obtain ⟨code,inj⟩ := code1541 (E:=E) (Erdos366.AgreeGate.Batch (localData A) m)
  have hs := unmarkedTap1537 d sys (r.start i) (reduction A m) code w q.p a c ho ht ha inj
    r.ready r.dep.le r.centered hg vol (raw r [] q a j₀ c sys.v₀)
  exact paid r.hb r.δ r.hδ [] q a j₀ c code _ hn hprev hs l hl z hz

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawIdentity1541
#print axioms Erdos366.Skeleton.Neutral.rawNet1541
