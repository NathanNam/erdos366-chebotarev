import SK1529Raw
import SK1527End
import SK1525End
import SK1520End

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

structure Run1530 (G : ℕ) where
  B : Board L E G (symbols1518 d) (degree1522 E)
  t : Fin (lengthOf B) → ℝ
  x₁ : Fin (lengthOf B) → Fin (symbols1518 d+1) → ℝ
  P₀ : Supply B
  p : ℕ
  boardC : B.C = span1518 d
  belongs : ∀ i s, ∀ r ∈ B.P i s, (r.leaf,r.aut) = i
  caps : Caps B C
  nd : distinct1511 B
  translated : translated1512 d B (letter1518 d) current (offset1518 d)
  pl : Erdos366.GroupOrder.Placed G B.J B.P B.R (degree1522 E) x₁ t
  avoids : ∀ c, P₀.p c ∉ support1501 pr ∧ P₀.p c ≠ p₀ G ∧
          ∀ b, P₀.q c b ∉ support1501 pr ∧ P₀.q c b ≠ p₀ G
  joint : B.R none = Real.log p ∧ p.Prime ∧ p ∉ support1501 pr ∧ p ≠ p₀ G ∧
      Split E p ∧ Nonempty (PPlace E p) ∧
      (G:ℝ)^6 ≤ Real.log p ∧ Real.log p ≤ (G:ℝ)^6 + 1 + grain G
  tree : Tree L Unit
  tag : L → Sector
  centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree)
  dep : depth tree = depth shape
  ord : Ordered ambient tree
  aligned : Erdos366.ShadowAngles.Matches (Real.exp (-((Real.log G)^4))) shape tree
  sep : Erdos366.SameGate.Separate tree
  all : ∀ x, occurs x tree
  level : Erdos366.SameGate.level tree = d.depth
  labels₀ : labels tag tree
  shares : ∀ x, Erdos366.SameGate.share tree x = share d x
  mass : ∀ x, (tag x).mass ≤ (rootSector tree).mass
  ready : Erdos366.ShadowGate.Ready (depth shape) (finrank ℚ E) G 2
  cond : Conditions B t C (envelope1514 G) 9 tag tree (share d)
  hb : 0 < batch G
  δ : 𝓞 E
  hδ : ∀ v ∈ Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr)), OneStep v δ
  prep : Prepared (Erdos366.RingGate.actual (Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))) hb δ hδ)
  N : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)
  start : Fin (G+1) → Cell1504 G δ tag ambient tree
  M : Factors B
  F : Update G δ Unit tag ambient tree
  old : books1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) start current
  initial : ∀ word, Sized (envelope1514 G) (toFrame1505 (start (reserveIndex1513 d word)))
  prices :
    let W := baseWidth1514 d pr p₀ G
    let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
    let d₀ := denom1514 d
    let x₀ := Erdos366.WidthRange.x d₀ (p₀ G) G
    let y₀ := Erdos366.WidthRange.y d₀ G
    let digits := Erdos366.LeafScale.digits (finrank ℚ E) d₀ G
    ∀ {c₁ : ℝ} (r : List (Move1493Wide d G c₁)) (q : Array1497Wide d p₀ r W)
        (l : Fin q.p.A) (j : Fin G) (c : Alphabet d),
        let word := put1509 j.val (q.word l) c
        let i := (reserveIndex1513 d word).val
        let z := q.p.width l + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0)
        let cell := start (reserveIndex1513 d word)
        cell.leaf.M = N ∧
        ∃ n : L → ↥s → ℕ,
          (∀ b v, (n b v : ℝ) = share d b * Erdos366.BatchGate.lengths s
            (sourceH (primes1514 pr) (p₀ G) d₀ x₀ y₀ i) (p₀ G) (batch G) digits v) ∧
          Erdos366.RingGate.Labels (Erdos366.RingGate.actual s hb δ hδ) N cell.leaf.L n ∧
          ∀ b, LogPrices E (share d b * z) (Real.log G) (cell.leaf.L b)
  rates : Rates B P₀ t M
  valid : ∀ b p, Added b p (F b p)
  represented : represented1509Wide d B (letter1518 d) t p₀
    (recorded1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) start current B t (offset1518 d) old)
  bills : stepBills1497Wide d sys p₀ pr cap Z C (depth shape) 9 103 1
    (live1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) start current B (letter1518 d) t
      (offset1518 d) F M old)

variable (r : Run1530 d sys p₀ pr cap Z C shape current G)

def schedule1530 : Schedule1497Wide d p₀ cap G (baseWidth1514 d pr p₀ G) :=
  live1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) r.start current r.B (letter1518 d) r.t
      (offset1518 d) r.F r.M r.old

def offers1530 := offers1497Wide d p₀ pr cap (schedule1530 d sys p₀ pr cap Z C shape current r)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Run1530
#print axioms Erdos366.Skeleton.Neutral.schedule1530
#print axioms Erdos366.Skeleton.Neutral.offers1530
