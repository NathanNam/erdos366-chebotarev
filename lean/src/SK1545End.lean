import SK1545Depth
import SK1542End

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
open scoped BigOperators Asymptotics
set_option maxHeartbeats 14500000
set_option maxRecDepth 25000

omit [IsGalois ℚ E] in
theorem viaSweep1545 (hp : splitSequence E pr p₀) (rep : Represents sys Z)
    (hc : 1 ≤ C) (hcap : 0 < cap)
    (scale : Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (R e : ℕ → ℝ) (he : Tendsto (fun g => e g/(g:ℝ)) atTop (𝓝 0))
    (hn : ∀ᶠ G in atTop, 0 ≤ R G) (hr : R =O[atTop] (fun g => (g:ℝ)^(1/4:ℝ)))
    (last : ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G → ∀ k : Fin (G^40),
        let a := schedule1530 d sys p₀ pr cap Z C shape current r t i.j
        let l := k.val + 1
        let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
        let b := (𝔼 z, u z) - radius203 G cap
        let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
        let q := asFactors1497Wide d p₀ pr t a
        let v := fun z : Fin a.p.A × Fin (Count d) => q.width l z.1 + selectedWidth187 d p₀ G i.M z.2
        let I := cells229 (XZ d a.p) (Fin (Count d))
        b ∈ Set.Icc 0 ((G:ℝ)^250) → (∀ z, u z ∈ Set.Icc ((G:ℝ)^6) ((G:ℝ)^250)) →
        (∀ j c, pieceNet228 d a.p sys pr l b j c ≤
          b * chargeWidth228 d a.p pr l (reserveDepth d p₀ G) j c + e G) ∧
        (∀ o : I ≃ Fin (Fintype.card I),
          (∀ x y, rank1543 d p₀ t a x.1 < rank1543 d p₀ t a y.1 → o x < o y) →
          Antitone (fun k => u (o.symm k).1) →
          ∃ w : FinPlace E, step229 (XZ d a.p) i.M pr l w o lo (u ⊔ lo) v (R G) (e G))) :
    selection1531 d sys p₀ pr cap Z C shape current := by
  let W := fun g : ℕ => tariffCap1544 d * (g:ℝ)^100
  let hi := fun g : ℕ => budget203 g cap (W g) ((Count d:ℝ)*R g) ((Count d:ℝ)*e g)
  have ec : Tendsto (fun g => (Count d:ℝ)*e g/(g:ℝ)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_zero] using he.const_mul (Count d:ℝ)
  have bound : Tendsto (fun g : ℕ => hi g/(g:ℝ)) atTop (𝓝 0) :=
    rate203 (H:=cap) (e:=fun g => (Count d:ℝ)*e g)
      (R:=fun g => (Count d:ℝ)*R g) (W:=W) ec (hr.const_mul_left _)
      ((Asymptotics.isBigO_refl (fun g : ℕ => (g:ℝ)^100) atTop).const_mul_left _)
  refine lastOnly1542 d sys p₀ pr cap Z C shape current hp rep hc hi bound ?_
  obtain ⟨hw,tari⟩ := tariff1544 d p₀ pr scale
  filter_upwards [last,hn,tari,depth1545 d p₀ hcap,eventually_gt_atTop 0]
    with G good hR tar depthBound hg
  obtain ⟨r,joint⟩ := good
  refine ⟨r,?_⟩
  intro Q i t ht
  let a := schedule1530 d sys p₀ pr cap Z C shape current r t i.j
  apply terminal1543 d sys p₀ pr t a i hg hcap (W:=W G) (R:=R G) (e:=e G)
    (mul_nonneg hw (by positivity)) hR
  intro k
  have hb := depthBound t a i
  have h := joint i t ht k hb.1 hb.2
  exact ⟨tar t a i (k.val+1), h.1, sweep1543 d sys p₀ pr t a i (k.val+1) (R G) (e G) h.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.viaSweep1545
