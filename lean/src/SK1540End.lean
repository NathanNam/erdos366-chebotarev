import SK1540Path
import SK1539End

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
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000

variable (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2))

def pre1540 :=
  recorded1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) r.start current r.B r.t (offset1518 d) r.old

def unmarkedArray1540 :
    Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) (baseWidth1514 d pr p₀ G) :=
  let q := pre1540 d sys p₀ pr cap Z C shape current r [] j
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  active1507Wide d p₀ [] (blank1540 d p₀ q) (seed1540 d p₀ start q)

omit [IsGalois ℚ E] in
theorem rootBills1540 (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      priced1495 d sys pr (asFactors1497Wide d p₀ pr [] q)
        (Q [] j) (reserveRows187 d) 0 Z C (depth shape) 9 103 1 := by
  filter_upwards [thresholds1520 d C (span1518 d) 0 (symbols1518 d) (degree1522 E) (depth shape) hc,
    eventually_gt_atTop 0] with G big hg r j
  have bound (l : L) := (r.mass l).trans
    (le_mul_of_one_le_right (rootSector r.tree).mass_pos.le hc)
  obtain ⟨_,top,_,_,lim,n⟩ := big r.B r.t r.tag r.tree r.pl r.caps r.boardC.le bound
  simp only [mul_zero,add_zero] at top
  let U := pre1540 d sys p₀ pr cap Z C shape current r
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  let q := U [] j
  let A := seed1540 d p₀ start q
  let B := arr1509Wide d r.B (letter1518 d) r.F r.M start p₀ U [] j
  have off (c) : r.P₀.p c ∉ support1501 pr ∧ ∀ b, r.P₀.q c b ∉ support1501 pr :=
    ⟨(r.avoids c).1,fun b => ((r.avoids c).2.2 b).1⟩
  exact firstBills1539 d p₀ (blank1540 d p₀ q) q A B sys pr rep r.ready r.ord r.labels₀
    r.dep.le r.centered top rfl
    (rootWalk1540 d p₀ r.B (letter1518 d) r.F r.M start r.t U j r.P₀ pr r.valid r.cond
      r.rates r.initial lim n off r.represented hg)

omit [IsGalois ℚ E] in
theorem firstComparison1540 (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      basal1493 d sys p₀ pr (asFactors1497Wide d p₀ pr [] q) ≤
        basal1493 d sys p₀ pr (Q [] j) + error1493 d G := by
  filter_upwards [basalCost1495 d sys pr Z C (depth shape) 9 103 1 rep (zero_lt_one.trans_le hc),
    rootBills1540 d sys p₀ pr cap Z C shape current rep hc, eventually_gt_atTop 0]
    with G compare bills hg r j
  intro q Q
  let b := net1493 d sys p₀ pr (Q [] j) (reserveRows187 d) 0
  have he : prefixMean G (fun l => b l + error1493 d G) =
      basal1493 d sys p₀ pr (Q [] j) + error1493 d G :=
    (levelMeanAdd187 G b (fun _ => error1493 d G)).trans
      (congrArg (prefixMean G b + ·) (levelMeanConst187 hg _))
  refine le_trans ?_ he.le
  apply levelMeanMono187
  intro l
  let X := asFactors1497Wide d p₀ pr [] q
  have h := compare X (Q [] j) _ _ (bills r j) l
  exact (sub_le_sub h (le_refl (linear203
    (tariff1493 d X.p p₀ (reserveRows187 d) (X.width (l.val+1))) 0
      (fun z => X.p.floor z.1 + (0 : Fin (Count d) → ℝ) z.2)))).trans_eq
    (by rw [add_sub_right_comm]; rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pre1540
#print axioms Erdos366.Skeleton.Neutral.unmarkedArray1540
#print axioms Erdos366.Skeleton.Neutral.rootBills1540
#print axioms Erdos366.Skeleton.Neutral.firstComparison1540
