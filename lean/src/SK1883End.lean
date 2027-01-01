import SK1881End
import SK1870End
import SK1868End
import SK1782End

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

section

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  (p₀ : ℕ → ℕ) (cap W : ℝ)
  (start : Fin (G+1) → Cell1504 G δ tag I tree)
  (current : ↥d.positiveMass → Labels E L)

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
   (t : Fin (lengthOf B) → ℝ) (θ : ℝ) (pr : Finset Nat.Primes)
   {C V : ℝ} {D m u power : ℕ}

def live1883 (F : Update1843 G δ tag I tree) (M : Factors1856 B)
    (old : books1515Wide d p₀ cap W start current) : Schedule1497Wide d p₀ cap G W :=
  let U := recorded1515Wide d p₀ cap W start current B t θ old
  let init := fun w => toFrame1505 (start (reserveIndex1513 d w))
  primed1507Wide d p₀ U (arr1864 d B sym F M init p₀ U)
end

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

structure Run1883 (G : ℕ) where
  B : Board L E G (symbols1518 d) (degree1522 E)
  t : Fin (lengthOf B) → ℝ
  x₁ : Fin (lengthOf B) → Fin (symbols1518 d+1) → ℝ
  P₀ : Supply1856 B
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
  M : Factors1856 B
  F : Update1843 G δ tag ambient tree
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
  rates : Rates1856 B P₀ t M
  valid : ∀ b p, Safe1842 b p → Added1837 b p (F b p)
  represented : represented1509Wide d B (letter1518 d) t p₀
    (recorded1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) start current B t (offset1518 d) old)
  balance : ∀ a s l, (∑ d, Real.log (Fintype.card (M a s d l).A)) =
        ∑ d, Real.log (Fintype.card (Residue (M a s d l).toMultiplier))
  repr : Represents sys Z
  positive : 0 < cap
  topBound : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G
  lim : Erdos366.Paths.heightAt (envelope1514 G) (G * stride B) ≤ C*(G:ℝ)^103
  steps : stride B ≤ G^1

variable (r : Run1883 d sys p₀ pr cap Z C shape current G)

def schedule1883 : Schedule1497Wide d p₀ cap G (baseWidth1514 d pr p₀ G) :=
  live1883 d p₀ cap (baseWidth1514 d pr p₀ G) r.start current r.B (letter1518 d) r.t
      (offset1518 d) r.F r.M r.old

def offers1883 := offers1497Wide d p₀ pr cap (schedule1883 d sys p₀ pr cap Z C shape current r)

def sharpRun1883 (K : ℝ) (r : Run1883 d sys p₀ pr cap Z C shape current G) : Prop :=
  let p := p₀ G
  let s := primes1514 pr
  0 < p ∧ p ∉ s ∧ Real.log p ≤ 2*(Real.log G)^3 ∧
  (∀ σ : E →+* ℂ, ‖σ r.δ‖ ≤ (((∏ q ∈ insert p s, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) ∧
  (∀ i, sharp1552 K (r.start i).leaf r.tree (r.start i).out) ∧
  ∀ b u, sharpFrame1552 K (r.F b u)

def uniformRun1883 (r : Run1883 d sys p₀ pr cap Z C shape current G) : Prop :=
  ∀ b u, uniformFrame1765 (r.F b u)

def layoutRun1883 (r : Run1883 d sys p₀ pr cap Z C shape current G) : Prop :=
  ∀ b u, layoutFrame1782 (r.F b u)

theorem runs1883 {R : ℝ} (ck : Erdos366.ShadowField.Control E R) (hi : Imaginary E) (frame : frame1492 sys) (primes : SplitIntervals1876)
    (hp : 0 < cap) :
    ∃ (p₀ : ℕ → ℕ) (Z : ScaledModel sys.v₀ 0) (C : ℝ)
      (shape : Tree L Unit) (current : ↥d.positiveMass → Labels E L),
      splitSequence E pr p₀ ∧ Represents sys Z ∧ 1 ≤ C ∧
      Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
      (∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A)) ∧
      Erdos366.SameGate.Separate shape ∧ (∀ l, occurs l shape) ∧
      Erdos366.SameGate.level shape = d.depth ∧
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      ∀ᶠ G : ℕ in atTop, ∃ r : Run1883 d sys p₀ pr cap Z C shape current G,
        sharpRun1883 d sys p₀ pr cap Z C shape current R r ∧
        uniformRun1883 d sys p₀ pr cap Z C shape current r ∧
        layoutRun1883 d sys p₀ pr cap Z C shape current r := by
  obtain ⟨Z,rep,_,_⟩ := pairedRing1523 sys (pair1492 frame)
  obtain ⟨p₀,seq,all⟩ := source1552 d pr hi
  obtain ⟨scale,event⟩ := initial1514 d pr p₀ seq
  obtain ⟨curr,K,C,good,_,_,one,place⟩ := align1881 d pr p₀ primes hi seq
  obtain ⟨sh,sep,occ,level,lay⟩ := layout1527 d
  refine ⟨p₀,Z,C,sh,curr,seq,rep,one,scale,Erdos366.MomentProof.bump_negligible,
    sep,occ,level,good,?_⟩
  filter_upwards [all,event,place C le_rfl,lay,thresholds1520 d C (span1518 d) cap (symbols1518 d)
    (degree1522 E) (depth sh) one] with G supply widths schedule tree big
  obtain ⟨hb,entry⟩ := supply
  obtain ⟨hx,rd,pos,hv,lin⟩ := widths
  obtain ⟨B,t,x₁,P₀,p,c,_,lab,hC,nd,tr,pl,off,joint⟩ := schedule
  obtain ⟨u,tag,center,dep,ord,align,sepu,pres,lvl,labels₀,shares,mass⟩ := tree
  have bound (l : L) := (mass l).trans
    (le_mul_of_one_le_right (rootSector u).mass_pos.le one)
  obtain ⟨ready,top,cond,room,lim,n⟩ := big B t tag u pl hC c.le bound
  have hlog := entry.2.2.2.1
  obtain ⟨δ,hδ,bd,prep,N,start,initial,init,prices⟩ :=
    initial1552 d (primes1514 pr) p₀ (denom1514 d)
      (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G)
      (Erdos366.WidthRange.x (denom1514 d) (p₀ G) G) (Erdos366.WidthRange.y (denom1514 d) G)
      hb tag ambient u (envelope1514 G) (baseWidth1514 d pr p₀ G)
      ck entry ord labels₀ hx lin rd pos hv
  obtain ⟨M,rates,_,balance⟩ := shared1870 B P₀ t pl (by linarith only [cond.logs]) room
  obtain ⟨F,valid,updates,project,lay'⟩ := update1843 (δ := δ) Z ck (by linarith only [hlog]) ord labels₀
  let W := baseWidth1514 d pr p₀ G
  obtain ⟨old,matching⟩ := markersAt1512Wide d B (letter1518 d) t p₀ curr (offset1518 d)
    (rawSchedule1515Wide d p₀ cap W start curr) cond.one cond.cap nd pl.2.1.2.1 tr
  exact ⟨⟨B,t,x₁,P₀,p,c,lab,hC,nd,tr,pl,off,joint,u,tag,center,dep,ord,align,
    sepu,pres,lvl,labels₀,shares,mass,ready,cond,hb,δ,hδ,prep,N,start,M,F,old,
    init,prices,rates,valid,matching,balance,rep,hp,top,lim,n⟩,⟨entry.1,entry.2.1,entry.2.2.1,bd,initial,updates⟩,project,lay'⟩

omit [IsGalois ℚ E] in
theorem steps1883 (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ r : Run1883 d sys p₀ pr cap Z C shape current G,
      let Q := offers1883 d sys p₀ pr cap Z C shape current r
      ∀ (i : Move1493Wide d G cap) (t : List (Move1493Wide d G cap)),
        (i::t).length < G → ∀ j : Fin (G^2),
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤
          basal1493 d sys p₀ pr (Q (i::t) j) + error1493 d G := by
  filter_upwards [accuracy1840 rep (zero_lt_one.trans_le hc) (depth shape) 9 103 1 2]
    with G ok r
  let W := baseWidth1514 d pr p₀ G
  let U := recorded1515Wide d p₀ cap W r.start current r.B r.t (offset1518 d) r.old
  let init := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  let A := arr1864 d r.B (letter1518 d) r.F r.M init p₀ U
  refine steps1868 d p₀ U A pr C 9 103 1 rep ok r.ord r.labels₀ r.dep.le r.centered
    r.positive r.topBound ?_
  intro i t hx j
  exact alignedPath1864 d r.B (letter1518 d) r.F r.M init r.t p₀ U t j r.P₀ pr
    r.valid r.cond r.rates r.initial r.lim r.steps
    (fun a => ⟨(r.avoids a).1,fun b => ((r.avoids a).2.2 b).1⟩) r.represented i hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.live1883
#print axioms Erdos366.Skeleton.Neutral.Run1883
#print axioms Erdos366.Skeleton.Neutral.schedule1883
#print axioms Erdos366.Skeleton.Neutral.offers1883
#print axioms Erdos366.Skeleton.Neutral.sharpRun1883
#print axioms Erdos366.Skeleton.Neutral.uniformRun1883
#print axioms Erdos366.Skeleton.Neutral.layoutRun1883
#print axioms Erdos366.Skeleton.Neutral.runs1883
#print axioms Erdos366.Skeleton.Neutral.steps1883
