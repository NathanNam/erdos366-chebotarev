import SK1530Run
import SK1523End
import SK1492Frame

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

theorem runs1530 (hi : Imaginary E) (frame : frame1492 sys) (primes : PrincipalIntervals)
    (hp : 0 < cap) :
    ∃ (p₀ : ℕ → ℕ) (Z : ScaledModel sys.v₀ 0) (C : ℝ)
      (shape : Tree L Unit) (current : ↥d.positiveMass → Labels E L),
      splitSequence E pr p₀ ∧ Represents sys Z ∧ 1 ≤ C ∧
      Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
      (∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A)) ∧
      Erdos366.SameGate.Separate shape ∧ (∀ l, occurs l shape) ∧
      Erdos366.SameGate.level shape = d.depth ∧
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      ∀ᶠ G : ℕ in atTop, Nonempty (Run1530 d sys p₀ pr cap Z C shape current G) := by
  obtain ⟨Z,rep,_,_⟩ := pairedRing1523 sys (pair1492 frame)
  obtain ⟨p₀,seq,scale,_,all⟩ := alphabets1514Wide d pr hi
  obtain ⟨curr,K,C,good,_,_,one,place⟩ := align1525 d pr p₀ primes hi seq
  obtain ⟨sh,sep,occ,level,lay⟩ := layout1527 d
  refine ⟨p₀,Z,C,sh,curr,seq,rep,one,scale,fun A => (all A).mono (fun _ h => h.1),
    sep,occ,level,good,?_⟩
  filter_upwards [all 1,place C le_rfl,lay,thresholds1520 d C (span1518 d) cap (symbols1518 d)
    (degree1522 E) (depth sh) one] with G supply schedule tree big
  obtain ⟨_,hb,entry⟩ := supply
  obtain ⟨B,t,x₁,P₀,p,c,_,lab,hC,nd,tr,pl,off,joint⟩ := schedule
  obtain ⟨u,tag,center,dep,ord,align,sepu,pres,lvl,labels₀,shares,mass⟩ := tree
  have bound (l : L) := (mass l).trans
    (le_mul_of_one_le_right (rootSector u).mass_pos.le one)
  obtain ⟨ready,top,cond,room,lim,n⟩ := big B t tag u pl hC c.le bound
  obtain ⟨δ,hδ,prep,N,start,M,F,old,init,prices,rates,valid,matching,bills⟩ :=
    launch1515Wide d p₀ cap curr B (letter1518 d) t (offset1518 d) pr rep ready
      ord labels₀ dep.le center hp top P₀ cond pl room hb entry lim n
      (fun a => ⟨(off a).1,fun b => ((off a).2.2 b).1⟩) nd tr
  exact ⟨⟨B,t,x₁,P₀,p,c,lab,hC,nd,tr,pl,off,joint,u,tag,center,dep,ord,align,
    sepu,pres,lvl,labels₀,shares,mass,ready,cond,hb,δ,hδ,prep,N,start,M,F,old,
    init,prices,rates,valid,matching,bills⟩⟩

omit [IsGalois ℚ E] in
theorem steps1530 (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ r : Run1530 d sys p₀ pr cap Z C shape current G,
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      ∀ (i : Move1493Wide d G cap) (t : List (Move1493Wide d G cap)),
        (i::t).length < G → ∀ j : Fin (G^2),
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤
          basal1493 d sys p₀ pr (Q (i::t) j) + error1493 d G := by
  filter_upwards [transition1495Wide d sys p₀ pr cap Z C (depth shape) 9 103 1 rep
    (zero_lt_one.trans_le hc)] with G step r
  exact step _ (installations1497Wide d sys p₀ pr cap Z C (depth shape) 9 103 1
    (schedule1530 d sys p₀ pr cap Z C shape current r) r.bills)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.runs1530
#print axioms Erdos366.Skeleton.Neutral.steps1530
