import SK1515Apply
import SK1514End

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
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 3900000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  (p₀ : ℕ → ℕ) (cap : ℝ)
  (current : ↥d.positiveMass → Labels E L)

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
   (t : Fin (lengthOf B) → ℝ) (θ : ℝ) (pr : Finset Nat.Primes)
   {C : ℝ} {D m u power : ℕ}

open Erdos366.RingGate Erdos366.MomentProof

theorem launch1515 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z)
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (P₀ : Supply B) (H : Conditions B t C (envelope1514 G) m tag tree (share d))
    {x₁ : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x₁ t)
    (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8)
    (hb : 0 < batch G) (entry : entry1514 d pr p₀ G hb)
    (lim : heightAt (envelope1514 G) (G * stride B) ≤ C*(G:ℝ)^u) (steps : stride B ≤ G^power)
    (off : ∀ c, P₀.p c ∉ support1501 pr ∧ ∀ b, P₀.q c b ∉ support1501 pr)
    (nd : distinct1511 B) (h : translated1512 d B sym current θ) :
    let W := baseWidth1514 d pr p₀ G
    let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
    let d₀ := denom1514 d
    let x₀ := Erdos366.WidthRange.x d₀ (p₀ G) G
    let y₀ := Erdos366.WidthRange.y d₀ G
    let digits := Erdos366.LeafScale.digits (finrank ℚ E) d₀ G
    ∃ (δ : 𝓞 E) (hδ : ∀ v ∈ s, OneStep v δ),
      Prepared (Erdos366.RingGate.actual s hb δ hδ) ∧
      ∃ (N : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
        (start : Fin (G+1) → Cell1504 G δ tag I tree)
        (M : Factors B) (F : Update G δ Unit tag I tree)
        (old : books1515 d p₀ cap W start current),
      (∀ word, Sized (envelope1514 G) (toFrame1505 (start (reserveIndex1513 d word)))) ∧
      (∀ {c₁ : ℝ} (r : List (Move1493 d G c₁)) (q : Array1497 d p₀ r W)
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
          ∀ b, LogPrices E (share d b * z) (Real.log G) (cell.leaf.L b)) ∧
      Rates B P₀ t M ∧ (∀ b p, Added b p (F b p)) ∧
      represented1509 d B sym t p₀ (recorded1515 d p₀ cap W start current B t θ old) ∧
      stepBills1497 d sys p₀ pr cap Z C D m u power
        (live1515 d p₀ cap W start current B sym t θ F M old) := by
  obtain ⟨δ₀,hδ,prepared,N,first,size,prices⟩ := entry tag I tree ht lab
  obtain ⟨M,F,old,rates,valid,covered,bills⟩ :=
    apply1515 d p₀ cap (baseWidth1514 d pr p₀ G) first current B sym t θ pr
      repr ready ht lab hd centered hp hG P₀ H pl big size lim steps off nd h
  exact ⟨δ₀,hδ,prepared,N,first,M,F,old,size,prices,rates,valid,covered,bills⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.launch1515
