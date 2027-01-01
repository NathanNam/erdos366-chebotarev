import SK1883End
import SK1804End
import SK1867End
import SK1748End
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


section
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile

open Global366.GainLink.Packet

open Erdos366.Phases Erdos366.GroupOrder Erdos366.Paths Erdos366.SingleRuns
set_option maxHeartbeats 8900000
set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ}

variable {k e : ℕ} (B : Board L E G k e)
  (sym : Alphabet d → Fin (k+1))
  (F : Update1843 G δ tag I tree) (m : Factors1856 B)
  (start : (Fin G → Alphabet d) → Frame G δ Unit tag I tree)
  (t : Fin (lengthOf B) → ℝ)
  (U : Schedule1497Wide d p₀ cap G W)
  (j : Fin (G^2))

variable (supply : Supply1856 B) (pr : Finset Nat.Primes) {C V : ℝ} {w u power : ℕ}

omit [IsGalois ℚ E] in
theorem rootWalk1885 (valid : ∀ b p, Safe1842 b p → Added1837 b p (F b p))
    (H : Conditions B t C V w tag tree (share d)) (M : Rates1856 B supply t m)
    (init : ∀ z, Sized V (start z)) (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (steps : stride B ≤ G^power)
    (off : ∀ c, supply.p c ∉ support1501 pr ∧ ∀ b, supply.q c b ∉ support1501 pr)
    (hmarkers : represented1509Wide d B sym t p₀ U) (hg : 0 < G) (i : Alphabet d) :
    let q := U [] j
    let e₀ := Equiv.prodComm (Fin q.p.A) (Alphabet d)
    linked1841 d pr C w u power (prime1498Wide d p₀ [] (blank1540 d p₀ q)).p
      (prime1498Wide d p₀ [] q).p (seed1540 d p₀ start q)
      (arr1864 d B sym F m start p₀ U [] j) e₀ e₀ i := by
  intro q e₀
  let a : Fin G := ⟨0,hg⟩
  let word := fun z : Fin q.p.A => word1509Wide d p₀ [] q (z,i)
  let signs := fun z => sym ∘ word z
  have same (z : Fin q.p.A) : signs z a = sym i := congrArg sym (putHere1509 a (q.word z) i)
  obtain ⟨h⟩ := pathWalk1863 d B signs (picks1509Wide d [] j) F m (fun z => start (word z)) a t
    supply pr valid H M (fun z => init (word z)) lim steps off (sym i) same
  refine ⟨{ h with
    start := ?_
    finish := h.finish
    origin := ?_
    result := ?_ }⟩
  · rw [h.start]
    funext z
    change fromFrame1505 (frames1857 B (signs z) F m (start (word z)) 0) = _
    rw [frames1857]
    rfl
  · intro z
    refine (h.origin z).trans ?_
    change ((initial B (signs z) (picks1509Wide d [] j) 0).map _).Perm
      (list1502 G q.p.κ₀ q.p.pos (now d (blank1540 d p₀ q).p i) ++ list1502 G 1 one_pos ∅)
    simp [Erdos366.Paths.initial,unlabelled1540,list1502]
  · intro z
    exact (h.result z).trans (hmarkers [] hg j (z,i))

end

section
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

variable (r : Run1883 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2))

def pre1885 :=
  recorded1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) r.start current r.B r.t (offset1518 d) r.old

def unmarkedArray1885 :
    Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) (baseWidth1514 d pr p₀ G) :=
  let q := pre1885 d sys p₀ pr cap Z C shape current r [] j
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  active1507Wide d p₀ [] (blank1540 d p₀ q) (seed1540 d p₀ start q)

end

section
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
theorem rootCost1885 (rep : Represents sys Z) (hc : 1 ≤ C) (A₁ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1885 d sys p₀ pr cap Z C shape current r j
      let Q := schedule1883 d sys p₀ pr cap Z C shape current r [] j
      ∀ (a : Fin Q.p.A) (c : Alphabet d) (l : ℕ) (z : ℝ),
      z ∈ Set.Icc 0 ((G:ℝ)^250) →
        pieceNet228 d q.p sys pr l z a c ≤ pieceNet228 d Q.p sys pr l z a c + 5 * (G:ℝ)^(-A₁) := by
  filter_upwards [thresholds1520 d C (span1518 d) 0 (symbols1518 d) (degree1522 E) (depth shape) hc,
    accuracy1840 rep (zero_lt_one.trans_le hc) (depth shape) 9 103 1 A₁,
    eventually_gt_atTop 0] with G big accurate hg r j
  have bound (l : L) := (r.mass l).trans
    (le_mul_of_one_le_right (rootSector r.tree).mass_pos.le hc)
  obtain ⟨_,_,_,_,lim,n⟩ := big r.B r.t r.tag r.tree r.pl r.caps r.boardC.le bound
  let U := pre1885 d sys p₀ pr cap Z C shape current r
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  let q := U [] j
  let A := seed1540 d p₀ start q
  let B := arr1864 d r.B (letter1518 d) r.F r.M start p₀ U [] j
  have off (c) : r.P₀.p c ∉ support1501 pr ∧ ∀ b, r.P₀.q c b ∉ support1501 pr :=
    ⟨(r.avoids c).1,fun b => ((r.avoids c).2.2 b).1⟩
  have walk := rootWalk1885 d p₀ r.B (letter1518 d) r.F r.M start r.t U j r.P₀ pr r.valid
    r.cond r.rates r.initial lim n off r.represented hg
  intro _ _ a c l z hz
  let e := Equiv.prodComm (Fin q.p.A) (Alphabet d)
  exact linkedCost1866 d pr C 9 103 1 (prime1498Wide d p₀ [] (blank1540 d p₀ q)).p
    (prime1498Wide d p₀ [] q).p A B e e c rep accurate r.ord r.labels₀ r.dep.le
    r.centered (walk c) a l z hz

omit [IsGalois ℚ E] in
theorem nextCost1885 (rep : Represents sys Z) (hc : 1 ≤ C) (A₁ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)) (x₀ : Move1493Wide d G cap), (x₀::t).length < G →
      ∀ j : Fin (G^2),
      let q := schedule1883 d sys p₀ pr cap Z C shape current r t x₀.j
      let Q := schedule1883 d sys p₀ pr cap Z C shape current r (x₀::t) j
      ∀ (l : ℕ) (z : ℝ), z ∈ Set.Icc 0 ((G:ℝ)^250) →
        ∀ (a : Fin Q.p.A) (c : Alphabet d), ∃ (b : Fin q.p.A) (u : Alphabet d),
          chargeWidth228 d q.p pr l (reserveDepth d p₀ G) b u =
            chargeWidth228 d Q.p pr l (reserveDepth d p₀ G) a c ∧
          pieceNet228 d q.p sys pr l z b u ≤ pieceNet228 d Q.p sys pr l z a c + 5 * (G:ℝ)^(-A₁) := by
  filter_upwards [thresholds1520 d C (span1518 d) 0 (symbols1518 d) (degree1522 E) (depth shape) hc,
    accuracy1840 rep (zero_lt_one.trans_le hc) (depth shape) 9 103 1 A₁,
    eventually_gt_atTop 0] with G big accurate _ r t x₀ hx j
  have bound (l : L) := (r.mass l).trans
    (le_mul_of_one_le_right (rootSector r.tree).mass_pos.le hc)
  obtain ⟨_,_,_,_,lim,n⟩ := big r.B r.t r.tag r.tree r.pl r.caps r.boardC.le bound
  let U := pre1885 d sys p₀ pr cap Z C shape current r
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  have off (c) : r.P₀.p c ∉ support1501 pr ∧ ∀ b, r.P₀.q c b ∉ support1501 pr :=
    ⟨(r.avoids c).1,fun b => ((r.avoids c).2.2 b).1⟩
  have walk := alignedPath1864 d r.B (letter1518 d) r.F r.M start r.t p₀ U t j
    r.P₀ pr r.valid r.cond r.rates r.initial lim n off r.represented x₀ hx
  let cell := arr1864 d r.B (letter1518 d) r.F r.M start p₀ U
  exact walkStep1867 d p₀ t x₀ (U t x₀.j) (U (x₀::t) j) (cell t x₀.j) (cell (x₀::t) j)
    pr C 9 103 1 rep accurate r.ord r.labels₀ r.dep.le r.centered hx walk

end

section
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
theorem walk1885 (rep : Represents sys Z) (hc : 1 ≤ C) (A₁ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let Q := schedule1883 d sys p₀ pr cap Z C shape current r t j
      ∀ (l : ℕ) (z : ℝ), z ∈ Set.Icc 0 ((G:ℝ)^250) →
        ∀ (a : Fin Q.p.A) (c : Alphabet d), ∃ i : Fin (G^2),
          let q := unmarkedArray1885 d sys p₀ pr cap Z C shape current r i
          ∃ (b : Fin q.p.A) (u : Alphabet d),
          chargeWidth228 d q.p pr l (reserveDepth d p₀ G) b u =
            chargeWidth228 d Q.p pr l (reserveDepth d p₀ G) a c ∧
          pieceNet228 d q.p sys pr l z b u ≤
            pieceNet228 d Q.p sys pr l z a c + ((t.length:ℝ)+1) * (5 * (G:ℝ)^(-A₁)) := by
  filter_upwards [rootCost1885 d sys p₀ pr cap Z C shape current rep hc A₁,
    nextCost1885 d sys p₀ pr cap Z C shape current rep hc A₁] with G root step r t
  induction t with
  | nil =>
    intro _ j Q l z hz a c
    refine ⟨j,a,c,rfl,?_⟩
    rw [List.length_nil,Nat.cast_zero,zero_add,one_mul]
    exact root r j a c l z hz
  | cons x₀ t ih =>
    intro ht j Q l z hz a c
    obtain ⟨b,u,hw,hnext⟩ := step r t x₀ ht j l z hz a c
    obtain ⟨i,e,d₁,hw',hprev⟩ := ih (by simp only [List.length_cons] at ht; omega) x₀.j l z hz b u
    refine ⟨i,e,d₁,hw'.trans hw,hprev.trans ?_⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul ((t.length:ℝ)+1) 1,one_mul,
      add_comm (((t.length:ℝ)+1) * _),← add_assoc]
    exact add_le_add_left hnext _

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rootWalk1885
#print axioms Erdos366.Skeleton.Neutral.pre1885
#print axioms Erdos366.Skeleton.Neutral.unmarkedArray1885
#print axioms Erdos366.Skeleton.Neutral.rootCost1885
#print axioms Erdos366.Skeleton.Neutral.nextCost1885
#print axioms Erdos366.Skeleton.Neutral.walk1885
