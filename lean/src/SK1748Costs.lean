import SK1748Step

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
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

omit [IsGalois ℚ E] in
theorem rootCost1748 (rep : Represents sys Z) (hc : 1 ≤ C) (A₁ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      let Q := schedule1530 d sys p₀ pr cap Z C shape current r [] j
      ∀ (a : Fin Q.p.A) (c : Alphabet d) (l : ℕ) (z : ℝ),
      z ∈ Set.Icc 0 ((G:ℝ)^250) →
        pieceNet228 d q.p sys pr l z a c ≤ pieceNet228 d Q.p sys pr l z a c + 5 * (G:ℝ)^(-A₁) := by
  filter_upwards [thresholds1520 d C (span1518 d) 0 (symbols1518 d) (degree1522 E) (depth shape) hc,
    accuracy1748 rep (zero_lt_one.trans_le hc) (depth shape) 9 103 1 A₁,
    eventually_gt_atTop 0] with G big accurate hg r j
  have bound (l : L) := (r.mass l).trans
    (le_mul_of_one_le_right (rootSector r.tree).mass_pos.le hc)
  obtain ⟨_,_,_,_,lim,n⟩ := big r.B r.t r.tag r.tree r.pl r.caps r.boardC.le bound
  let U := pre1540 d sys p₀ pr cap Z C shape current r
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  let q := U [] j
  let A := seed1540 d p₀ start q
  let B := arr1509Wide d r.B (letter1518 d) r.F r.M start p₀ U [] j
  have off (c) : r.P₀.p c ∉ support1501 pr ∧ ∀ b, r.P₀.q c b ∉ support1501 pr :=
    ⟨(r.avoids c).1,fun b => ((r.avoids c).2.2 b).1⟩
  have walk := rootWalk1540 d p₀ r.B (letter1518 d) r.F r.M start r.t U j r.P₀ pr r.valid
    r.cond r.rates r.initial lim n off r.represented hg
  intro _ _ a c l z hz
  let e := Equiv.prodComm (Fin q.p.A) (Alphabet d)
  exact linkedCost1748 d pr C 9 103 1 (prime1498Wide d p₀ [] (blank1540 d p₀ q)).p
    (prime1498Wide d p₀ [] q).p A B e e c rep accurate r.ord r.labels₀ r.dep.le
    r.centered (walk c) a l z hz

omit [IsGalois ℚ E] in
theorem nextCost1748 (rep : Represents sys Z) (hc : 1 ≤ C) (A₁ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)) (x₀ : Move1493Wide d G cap), (x₀::t).length < G →
      ∀ j : Fin (G^2),
      let q := schedule1530 d sys p₀ pr cap Z C shape current r t x₀.j
      let Q := schedule1530 d sys p₀ pr cap Z C shape current r (x₀::t) j
      ∀ (l : ℕ) (z : ℝ), z ∈ Set.Icc 0 ((G:ℝ)^250) →
        ∀ (a : Fin Q.p.A) (c : Alphabet d), ∃ (b : Fin q.p.A) (u : Alphabet d),
          pieceNet228 d q.p sys pr l z b u ≤ pieceNet228 d Q.p sys pr l z a c + 5 * (G:ℝ)^(-A₁) := by
  filter_upwards [thresholds1520 d C (span1518 d) 0 (symbols1518 d) (degree1522 E) (depth shape) hc,
    accuracy1748 rep (zero_lt_one.trans_le hc) (depth shape) 9 103 1 A₁,
    eventually_gt_atTop 0] with G big accurate _ r t x₀ hx j
  have bound (l : L) := (r.mass l).trans
    (le_mul_of_one_le_right (rootSector r.tree).mass_pos.le hc)
  obtain ⟨_,_,_,_,lim,n⟩ := big r.B r.t r.tag r.tree r.pl r.caps r.boardC.le bound
  let U := pre1540 d sys p₀ pr cap Z C shape current r
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  have off (c) : r.P₀.p c ∉ support1501 pr ∧ ∀ b, r.P₀.q c b ∉ support1501 pr :=
    ⟨(r.avoids c).1,fun b => ((r.avoids c).2.2 b).1⟩
  have walk := alignedPath1509Wide d r.B (letter1518 d) r.F r.M start r.t p₀ U t j
    r.P₀ pr r.valid r.cond r.rates r.initial lim n off r.represented x₀ hx
  let cell := arr1509Wide d r.B (letter1518 d) r.F r.M start p₀ U
  exact walkStep1748 d p₀ t x₀ (U t x₀.j) (U (x₀::t) j) (cell t x₀.j) (cell (x₀::t) j)
    pr C 9 103 1 rep accurate r.ord r.labels₀ r.dep.le r.centered hx walk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rootCost1748
#print axioms Erdos366.Skeleton.Neutral.nextCost1748
