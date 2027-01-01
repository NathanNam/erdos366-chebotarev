import SK1552Starts
import SK1552Renew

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

def sharpRun1552 (K : ℝ) (r : Run1530 d sys p₀ pr cap Z C shape current G) : Prop :=
  let p := p₀ G
  let s := primes1514 pr
  0 < p ∧ p ∉ s ∧ Real.log p ≤ 2*(Real.log G)^3 ∧
  (∀ σ : E →+* ℂ, ‖σ r.δ‖ ≤ (((∏ q ∈ insert p s, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) ∧
  (∀ i, sharp1552 K (r.start i).leaf r.tree (r.start i).out) ∧
  ∀ b u, sharpFrame1552 K (r.F b u)

theorem runs1552 {R : ℝ} (ck : Erdos366.ShadowField.Control E R) (hi : Imaginary E) (frame : frame1492 sys) (primes : PrincipalIntervals)
    (hp : 0 < cap) :
    ∃ (p₀ : ℕ → ℕ) (Z : ScaledModel sys.v₀ 0) (C : ℝ)
      (shape : Tree L Unit) (current : ↥d.positiveMass → Labels E L),
      splitSequence E pr p₀ ∧ Represents sys Z ∧ 1 ≤ C ∧
      Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
      (∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A)) ∧
      Erdos366.SameGate.Separate shape ∧ (∀ l, occurs l shape) ∧
      Erdos366.SameGate.level shape = d.depth ∧
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
        sharpRun1552 d sys p₀ pr cap Z C shape current R r := by
  obtain ⟨Z,rep,_,_⟩ := pairedRing1523 sys (pair1492 frame)
  obtain ⟨p₀,seq,all⟩ := source1552 d pr hi
  obtain ⟨scale,event⟩ := initial1514 d pr p₀ seq
  obtain ⟨curr,K,C,good,_,_,one,place⟩ := align1525 d pr p₀ primes hi seq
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
  obtain ⟨M,F₀,rates,ok⟩ := Erdos366.Paths.instruments (K := Unit) (δ := δ) B Z
    P₀ pl cond.logs room ord labels₀
  obtain ⟨F,valid,updates⟩ := update1552 ck (by linarith only [hlog]) ord labels₀ F₀ ok
  let W := baseWidth1514 d pr p₀ G
  obtain ⟨old,matching⟩ := markersAt1512Wide d B (letter1518 d) t p₀ curr (offset1518 d)
    (rawSchedule1515Wide d p₀ cap W start curr) cond.one cond.cap nd pl.2.1.2.1 tr
  let U := recorded1515Wide d p₀ cap W start curr B t (offset1518 d) old
  have bills := installation1509Wide d B (letter1518 d) F M (fun w => toFrame1505
    (start (reserveIndex1513 d w))) t p₀ U P₀ pr rep ready ord labels₀ dep.le center
    hp top valid cond rates init lim n (fun a => ⟨(off a).1,fun b => ((off a).2.2 b).1⟩) matching
  exact ⟨⟨B,t,x₁,P₀,p,c,lab,hC,nd,tr,pl,off,joint,u,tag,center,dep,ord,align,
    sepu,pres,lvl,labels₀,shares,mass,ready,cond,hb,δ,hδ,prep,N,start,M,F,old,
    init,prices,rates,valid,matching,bills⟩,entry.1,entry.2.1,entry.2.2.1,bd,initial,updates⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sharpRun1552
#print axioms Erdos366.Skeleton.Neutral.runs1552
