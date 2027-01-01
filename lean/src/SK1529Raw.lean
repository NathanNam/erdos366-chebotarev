import SK1529Install
import SK1515End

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


section

open scoped BigOperators
open Global366.GainLink.Packet

omit [IsGalois ℚ E] in
theorem totalWidth1513Wide (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (a : Fin q.p.A) (j : Fin G) (c : Alphabet d) :
    W - ((reserveIndex1513 d (put1509 j.val (q.word a) c)).val : ℝ) * reserveDepth d p₀ G =
      q.p.width a + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0) := by
  have ins := putSum1509 j (q.word a) c
    (fun z => if z ∈ zone1497 d then -reserveDepth d p₀ G else 0)
  rw [q.width,add_assoc,← ins]
  unfold reserveIndex1513
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_neg,sub_eq_add_neg]

end

section

open Erdos366.RawPacket
open Erdos366.MomentProof Erdos366.RingGate Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.CascadeGate Erdos366.TwoCuts Erdos366.BaseChange
open Global366.GainLink.Packet
open scoped NumberField

set_option maxHeartbeats 3500000

set_option maxRecDepth 16000

variable (S₀ : Finset ℕ) (p₀ : ℕ → ℕ) (d₀ digits x₀ y₀ : ℕ)
  (hb : 0 < batch G) (tag : L → Sector) (I : Sector) (tree : Tree L Unit) (V W : ℝ)

def available1513Wide : Prop :=
  let s := Erdos366.BatchGate.Places E (insert (p₀ G) S₀)
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    Prepared (Erdos366.RingGate.actual s hb δ h) ∧
    ∃ (M : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (a : Fin (G+1) → Cell1504 G δ tag I tree),
      let start := fun word => a (reserveIndex1513 d word)
      (∀ word, Sized V (toFrame1505 (start word))) ∧
      ∀ {cap : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
        (l : Fin q.p.A) (j : Fin G) (c : Alphabet d),
        let word := put1509 j.val (q.word l) c
        let i := (reserveIndex1513 d word).val
        let z := q.p.width l + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0)
        (start word).leaf.M = M ∧
        ∃ n : L → ↥s → ℕ,
          (∀ b v, (n b v : ℝ) = share d b * Erdos366.BatchGate.lengths s
            (sourceH S₀ (p₀ G) d₀ x₀ y₀ i) (p₀ G) (batch G) digits v) ∧
          Erdos366.RingGate.Labels (Erdos366.RingGate.actual s hb δ h) M (start word).leaf.L n ∧
          ∀ b, LogPrices E (share d b * z) (Real.log G) ((start word).leaf.L b)

omit [IsGalois ℚ E] in
theorem wordStarts1513Wide
    (H : Erdos366.UniformStep.Ready E G S₀ (share d) d₀ (p₀ G) digits hb)
    (ht : Ordered I tree) (lab : labels tag tree) (hx : G ≤ x₀)
    (hw : ∀ j ≤ G, Erdos366.BatchGate.width
      (sourceH S₀ (p₀ G) d₀ x₀ y₀ j) (p₀ G) (batch G) digits =
        W - (j:ℝ) * reserveDepth d p₀ G)
    (hd : 0 ≤ reserveDepth d p₀ G) (hw₀ : 0 ≤ W)
    (hV : W + 3*(Real.log G)^3 ≤ V) :
    available1513Wide d S₀ p₀ d₀ digits x₀ y₀ hb tag I tree V W := by
  have H' : ∀ j ≤ G, ∀ l, share d l * Erdos366.BatchGate.width
      (sourceH S₀ (p₀ G) d₀ x₀ y₀ j) (p₀ G) (batch G) digits + 3*(Real.log G)^3 ≤ V := by
    intro j hj l
    rw [hw j hj]
    refine le_trans (add_le_add_left ?_ _) hV
    have lo := posShare1502 d l
    have hi : share d l ≤ 1 := by
      unfold share
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc
      _ ≤ share d l * W := mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (by positivity) hd)) lo.le
      _ ≤ W := mul_le_of_le_one_left hw₀ hi
  obtain ⟨δ,h,hp,M,a,ha⟩ := raw1513 S₀ (share d) d₀ (p₀ G) digits x₀ y₀ hb H
    tag I tree ht lab V hx H'
  refine ⟨δ,h,hp,M,a,fun word => (ha (reserveIndex1513 d word)).1,?_⟩
  intro cap t q l j c word i z
  have hi : i ≤ G := Nat.le_of_lt_succ (reserveIndex1513 d word).isLt
  have eq : Erdos366.BatchGate.width (sourceH S₀ (p₀ G) d₀ x₀ y₀ i) (p₀ G) (batch G) digits = z :=
    (hw i hi).trans (totalWidth1513Wide d p₀ t q l j c)
  obtain ⟨_,hM,n,hn,lab',logs⟩ := ha (reserveIndex1513 d word)
  refine ⟨hM,n,hn,lab',?_⟩
  rw [← eq]
  exact logs

end

section

open Erdos366.RawPacket
open Module Erdos366.MomentProof Erdos366.RingGate Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.CascadeGate Erdos366.TwoCuts Erdos366.BaseChange
open Global366.GainLink.Packet Erdos366.WidthRange
open scoped NumberField

set_option maxHeartbeats 3200000

set_option maxRecDepth 16000

variable (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)

def entry1514Wide (G : ℕ) (hb : 0 < batch G) : Prop :=
  ∀ (tag : L → Sector) (I : Sector) (tree : Tree L Unit),
    Ordered I tree → labels tag tree →
    available1513Wide d (primes1514 pr) p₀ (denom1514 d)
      (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G)
      (Erdos366.WidthRange.x (denom1514 d) (p₀ G) G) (Erdos366.WidthRange.y (denom1514 d) G)
      hb tag I tree (envelope1514 G) (baseWidth1514 d pr p₀ G)

end

section

open Module Erdos366.MomentProof Erdos366.RingGate Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.CascadeGate Erdos366.TwoCuts Erdos366.BaseChange
open Global366.GainLink.Packet Erdos366.WidthRange
open scoped NumberField

set_option maxHeartbeats 3200000

set_option maxRecDepth 16000

variable (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)

theorem alphabets1514Wide (hi : Imaginary E) :
    ∃ p : ℕ → ℕ, splitSequence E pr p ∧
    Tendsto (fun G => baseWidth1514 d pr p G / (G:ℝ)^100) atTop (𝓝 1) ∧
    Tendsto (fun G => (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G:ℝ) / batch G)
      atTop (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A) ∧
      ∃ hb : 0 < batch G, entry1514Wide d pr p G hb := by
  obtain ⟨p,hp,hd,run⟩ := source1514 d pr hi
  obtain ⟨hW,event⟩ := initial1514 d pr p hp
  refine ⟨p,hp,hW,hd,fun A => ?_⟩
  filter_upwards [run A,event] with G h a
  obtain ⟨_,_,_,small,hb,H⟩ := h
  obtain ⟨hx,rd,pos,hv,lin⟩ := a
  refine ⟨small,hb,?_⟩
  intro tg i tree ht lab
  exact wordStarts1513Wide d _ _ _ _ _ _ hb tg i tree _ _ H ht lab hx lin rd pos hv

end

section

open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet

set_option maxHeartbeats 3900000

set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Module
open scoped NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  (p₀ : ℕ → ℕ) (cap W : ℝ)
  (start : Fin (G+1) → Cell1504 G δ tag I tree)
  (current : ↥d.positiveMass → Labels E L)

def rawSchedule1515Wide : Schedule1497Wide d p₀ cap G W := fun r _ =>
  install1497Wide d p₀ r W (rawPlan1515 d p₀ W start current)
    (Fintype.equivFin (words1515 d G)).symm

omit [IsGalois ℚ E] in
theorem rawReserve1515Wide (r : List (Move1493Wide d G cap)) (j : Fin (G^2)) :
    let p := (rawSchedule1515Wide d p₀ cap W start current r j).p
    ∀ a c, p.reserveWidth a c = p.width a - reserveDepth d p₀ G := by
  intro p a c
  rfl

end

section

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
  (p₀ : ℕ → ℕ) (cap W : ℝ)
  (start : Fin (G+1) → Cell1504 G δ tag I tree)
  (current : ↥d.positiveMass → Labels E L)

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
   (t : Fin (lengthOf B) → ℝ) (θ : ℝ) (pr : Finset Nat.Primes)
   {C V : ℝ} {D m u power : ℕ}

abbrev books1515Wide :=
  ∀ r j, Fin ((rawSchedule1515Wide d p₀ cap W start current r j).p.A) → Labels E L

def recorded1515Wide (old : books1515Wide d p₀ cap W start current) : Schedule1497Wide d p₀ cap G W :=
  fun r j => coveredAt1512Wide d B t p₀ r j (rawSchedule1515Wide d p₀ cap W start current r j)
     current θ (old r j)

def live1515Wide (F : Update G δ Unit tag I tree) (M : Factors B)
    (old : books1515Wide d p₀ cap W start current) : Schedule1497Wide d p₀ cap G W :=
  let U := recorded1515Wide d p₀ cap W start current B t θ old
  let init := fun w => toFrame1505 (start (reserveIndex1513 d w))
  primed1507Wide d p₀ U (arr1509Wide d B sym F M init p₀ U)

theorem apply1515Wide {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z)
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (P₀ : Supply B) (H : Conditions B t C V m tag tree (share d))
    {x₁ : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x₁ t)
    (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8)
    (init : ∀ w, Sized V (toFrame1505 (start (reserveIndex1513 d w))))
    (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u) (steps : stride B ≤ G^power)
    (off : ∀ c, P₀.p c ∉ support1501 pr ∧ ∀ b, P₀.q c b ∉ support1501 pr)
    (nd : distinct1511 B) (h : translated1512 d B sym current θ) :
    ∃ (M : Factors B) (F : Update G δ Unit tag I tree)
      (old : books1515Wide d p₀ cap W start current),
      Rates B P₀ t M ∧ (∀ b p, Added b p (F b p)) ∧
      represented1509Wide d B sym t p₀ (recorded1515Wide d p₀ cap W start current B t θ old) ∧
      stepBills1497Wide d sys p₀ pr cap Z C D m u power
        (live1515Wide d p₀ cap W start current B sym t θ F M old) := by
  obtain ⟨M,F,hM,valid⟩ := Erdos366.Paths.instruments (K := Unit) (δ := δ) B Z
    P₀ pl H.logs big ht lab
  obtain ⟨old,hcur⟩ := markersAt1512Wide d B sym t p₀ current θ
    (rawSchedule1515Wide d p₀ cap W start current) H.one H.cap nd pl.2.1.2.1 h
  let U := recorded1515Wide d p₀ cap W start current B t θ old
  refine ⟨M,F,old,hM,valid,hcur,?_⟩
  exact installation1509Wide d B sym F M (fun w => toFrame1505 (start (reserveIndex1513 d w)))
    t p₀ U P₀ pr repr ready ht lab hd centered hp hG valid H hM init lim steps off hcur

end

section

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

theorem launch1515Wide {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z)
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (P₀ : Supply B) (H : Conditions B t C (envelope1514 G) m tag tree (share d))
    {x₁ : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x₁ t)
    (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8)
    (hb : 0 < batch G) (entry : entry1514Wide d pr p₀ G hb)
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
        (old : books1515Wide d p₀ cap W start current),
      (∀ word, Sized (envelope1514 G) (toFrame1505 (start (reserveIndex1513 d word)))) ∧
      (∀ {c₁ : ℝ} (r : List (Move1493Wide d G c₁)) (q : Array1497Wide d p₀ r W)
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
      represented1509Wide d B sym t p₀ (recorded1515Wide d p₀ cap W start current B t θ old) ∧
      stepBills1497Wide d sys p₀ pr cap Z C D m u power
        (live1515Wide d p₀ cap W start current B sym t θ F M old) := by
  obtain ⟨δ₀,hδ,prepared,N,first,size,prices⟩ := entry tag I tree ht lab
  obtain ⟨M,F,old,rates,valid,covered,bills⟩ :=
    apply1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) first current B sym t θ pr
      repr ready ht lab hd centered hp hG P₀ H pl big size lim steps off nd h
  exact ⟨δ₀,hδ,prepared,N,first,M,F,old,size,prices,rates,valid,covered,bills⟩

end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.totalWidth1513Wide
#print axioms Erdos366.Skeleton.Neutral.available1513Wide
#print axioms Erdos366.Skeleton.Neutral.wordStarts1513Wide
#print axioms Erdos366.Skeleton.Neutral.entry1514Wide
#print axioms Erdos366.Skeleton.Neutral.alphabets1514Wide
#print axioms Erdos366.Skeleton.Neutral.rawSchedule1515Wide
#print axioms Erdos366.Skeleton.Neutral.rawReserve1515Wide
#print axioms Erdos366.Skeleton.Neutral.books1515Wide
#print axioms Erdos366.Skeleton.Neutral.recorded1515Wide
#print axioms Erdos366.Skeleton.Neutral.live1515Wide
#print axioms Erdos366.Skeleton.Neutral.apply1515Wide
#print axioms Erdos366.Skeleton.Neutral.launch1515Wide
