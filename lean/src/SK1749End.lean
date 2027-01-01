import SK1628End
import SK1747End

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
open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.AlignGate
open Erdos366.MomentProof Erdos366.RingGate Erdos366.BatchGate
open Erdos366.Length105 Module Global366.GainLink.Packet
open scoped NumberField
set_option maxHeartbeats 7500000
set_option maxRecDepth 17500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem rawSaturation1749 (hp : splitSequence E pr p₀) (τ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      {c₁ : ℝ} (path : List (Move1493Wide d G c₁))
      (q : Array1497Wide d p₀ path (baseWidth1514 d pr p₀ G))
      (l : Fin q.p.A) (j : Fin G) (c : Alphabet d),
      let i := reserveIndex1513 d (put1509 j.val (q.word l) c)
      let b := r.start i
      let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
      let d₀ := denom1514 d
      let H := sourceH (primes1514 pr) (p₀ G) d₀ (Erdos366.WidthRange.x d₀ (p₀ G) G)
        (Erdos366.WidthRange.y d₀ G) i.val
      let A := Erdos366.RingGate.actual s r.hb r.δ r.hδ
      let m := Erdos366.BatchGate.lengths s H (p₀ G) (batch G) (Erdos366.LeafScale.digits (finrank ℚ E) d₀ G)
      let w := q.p.width l + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0)
      ∀ (v : FinPlace E) (T : ScaledModel v 0), T.testPrice.SameTaps sys.C →
        ∀ h : ℝ, 0 ≤ h → h ≤ (G:ℝ)^300 →
          Asymptotic.const T.U ((batch G:ℝ) * (rootSector r.tree).mass *
            (h * finrank ℚ E * w - (G:ℝ)^(-τ))) ≤
          Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual T b.B b.body)
            (fun _ y => Erdos366.RingGate.reduction A m (b.out y)) h := by
  filter_upwards [actualRing1536 d sys p₀ pr cap Z C shape current hp (τ+1),
    Erdos366.ShadowGate.ready_eventually (depth shape) (finrank ℚ E) (τ+1),
    eventually_ge_atTop (2:ℕ)] with G law ready hg
  intro r c₁ path q l j c i b s d₀ H A m w v T same h hh top
  obtain ⟨z,lab,_,vol,lo,_,all⟩ := law r path q l j c
  obtain ⟨bounds,loss⟩ := all v T same h hh top
  have he : 0 < finrank ℚ E := finrank_pos
  have hc : 0 < fraction (finrank ℚ E) := by unfold fraction; positivity
  obtain ⟨⟨p,raw,_⟩,lower⟩ := bounds.2.2.2 (finrank ℚ E) w _ hc vol lo
  have le := lower p raw
  obtain ⟨k,_,hk⟩ := Erdos366.BillGate.deepest r.tree r.sep
  have dep : 0 < depth r.tree := by rw [← hk,r.level]; exact d.positive k
  have charge := cellPrice1536 b T s r.hb r.hδ m dep h hh top p (by
    convert raw using 1)
  have cost : Erdos366.PacketFamily.budget Unit r.tree G T ≤
      Erdos366.ShadowGate.budget T.U r.tree G (τ+1) (fun _ => 1) := by
    unfold Erdos366.PacketFamily.budget
    rw [Fintype.sum_unique]
    exact Erdos366.ShadowGate.uniform_error he ready r.dep.le r.centered
      (Erdos366.PacketFamily.coord_card E G) (.of_forall fun _ => zero_le_one)
  have low := (abs_le.mp (charge.trans cost)).1
  apply Erdos366.Decay105.combine T.U r.tree (A := τ) (S:=outline shape) (h:=h) (e:=finrank ℚ E) (w:=w) hg loss
  apply le_trans (sub_le_sub le (le_refl _))
  rw [sub_eq_add_neg,add_comm]
  exact le_sub_iff_add_le.mp low

end

section
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TwoCuts
open scoped BigOperators NumberField
set_option maxHeartbeats 4900000
set_option maxRecDepth 16500

omit [IsGalois ℚ E]
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.SingleRuns
open Global366.GainLink.Packet
open Module

variable (sys : WindowPrice.System E)
    {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
    {Q : Type} [Finite Q] [AddCommGroup Q]
    (red : Extension (batch G) δ → Q) (code : Q → 𝓞 E) (w : ℝ)

theorem unmarkedTap1749 (τ : ℝ) (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
    (ho : p.out = rootSector t) (ht : p.tag = tag) (ha : HEq (p.pkt a c) (piece1505 b))
    (hi : Function.Injective code) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G (τ+1))
    (hd : depth t ≤ D)
    (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (hg : 2 ≤ G)
    (hsize : Real.log (Nat.card Q) = (batch G:ℝ) * finrank ℚ E * w)
    (lower : ∀ Z : ScaledModel sys.v₀ 0, Z.testPrice.SameTaps sys.C →
      ∀ h : ℝ, 0 ≤ h → h ≤ (G:ℝ)^300 →
      Asymptotic.const Z.U ((batch G:ℝ) * (rootSector t).mass *
        (h * finrank ℚ E * w - (G:ℝ)^(-(τ+1)))) ≤
        Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual Z b.B b.body)
          (fun _ y => red (b.out y)) h) :
    let q := fun x => red (vector (batch G) δ x)
    sys.C.cost (tapped d p a c) + p.out.mass * (G:ℝ)^250 * Real.log (Nat.card Q) -
      (batch G:ℝ) * p.out.mass * (G:ℝ)^(-τ) ≤
      sys.C.cost (tapped d p a c + Test.tap (tap266 d p a c q code) ((G:ℝ)^250)) := by
  intro q
  have g2 : (2:ℝ) ≤ G := by exact_mod_cast hg
  have hG : 1 ≤ (G:ℝ) := by linarith
  have gp : 0 < (G:ℝ) := by linarith
  have two : 2*(G:ℝ)^(-(τ+1)) ≤ (G:ℝ)^(-τ) := by
    refine (mul_le_mul_of_nonneg_right g2 (by positivity : 0 ≤ (G:ℝ)^(-(τ+1)))).trans ?_
    conv_lhs => lhs; rw [← Real.rpow_one (G:ℝ)]
    rw [← Real.rpow_add gp,show 1+ -(τ+1) = -τ by ring]
  have htop : (G:ℝ)^250 ≤ (G:ℝ)^300 := pow_le_pow_right₀ hG (by decide)
  let w₀ := (batch G:ℝ) * (rootSector t).mass *
    ((G:ℝ)^250 * finrank ℚ E * w - (G:ℝ)^(-(τ+1)))
  have hq (y : b.Y) : q (fun i => coeff1501 δ i (b.out y)) = red (b.out y) :=
    congrArg red (recoverVec1537 (b.out y))
  have h := installed1537 d sys b q code ((G:ℝ)^250) w₀ p a c ho ht ha hi (by
    intro Z hZ
    simp only [hq]
    exact lower Z hZ _ (by positivity) htop)
  have fee : phase1503 E t G ≤
      (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-(τ+1)) / 4 :=
    Erdos366.TwoCuts.tree_bound finrank_pos ready hd hj (Erdos366.PacketFamily.coord_card E G)
  refine le_trans ?_ h
  rw [hsize,show p.out.mass = (rootSector t).mass from congrArg Sector.mass ho]
  unfold w₀
  have htiny := mul_le_mul_of_nonneg_left two
    (mul_nonneg (batch_pos G).le (rootSector t).mass_pos.le)
  have hpos : 0 ≤ (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-(τ+1)) :=
    mul_nonneg (mul_nonneg (batch_pos G).le (rootSector t).mass_pos.le) (by positivity)
  linarith only [fee,htiny,hpos]

end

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
open Erdos366.AgreeGate
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000

omit [IsGalois ℚ E] in
theorem rawNet1749 (hp : splitSequence E pr p₀) (τ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      ∀ (a : Fin q.p.A) (c : Alphabet d) (l : ℕ), l ≤ 2 * G^40 → ∀ z : ℝ, z ≤ (G:ℝ)^250 →
        z * chargeWidth228 d q.p pr l (reserveDepth d p₀ G) a c -
          (G:ℝ)^(-τ) ≤ pieceNet228 d q.p sys pr l z a c := by
  filter_upwards [rawSaturation1749 d sys p₀ pr cap Z C shape current hp (τ+1),
    Erdos366.ShadowGate.ready_eventually (depth shape) (finrank ℚ E) (τ+1),
    transferBounds1534 d pr p₀ hp,prefixDvd1628 d pr p₀,
    eventually_ge_atTop 2] with G raw ready transfer dvd hG r j
  have hg : 0 < G := Nat.lt_of_lt_of_le (by decide : 0 < 2) hG
  intro q a c l hl z hz
  let j₀ : Fin G := ⟨0,hg⟩
  let i := reserveIndex1513 d (put1509 j₀.val (q.word a) c)
  let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
  let d₀ := denom1514 d
  let H := sourceH (primes1514 pr) (p₀ G) d₀ (Erdos366.WidthRange.x d₀ (p₀ G) G)
    (Erdos366.WidthRange.y d₀ G) i.val
  let A := Erdos366.RingGate.actual s r.hb r.δ r.hδ
  let m := Erdos366.BatchGate.lengths s H (p₀ G) (batch G) (Erdos366.LeafScale.digits (finrank ℚ E) d₀ G)
  let w := q.p.width a + if c ∈ zone1497 d then -reserveDepth d p₀ G else 0
  obtain ⟨ho,ht,match₀⟩ := rawIdentity1541 d sys p₀ pr cap Z C shape current r j j₀ rfl
  obtain ⟨hn,hprev,ha⟩ := match₀ a c
  obtain ⟨_,hr,hp',split,out,over,hx,allH⟩ := transfer
  have vol := wideVolume1541 d pr p₀ hp' out split hx r.hb r.δ r.hδ [] q a j₀ c
  obtain ⟨code,inj⟩ := code1541 (E:=E) (Erdos366.AgreeGate.Batch (localData A) m)
  have hs := unmarkedTap1749 d sys (r.start i) (reduction A m) code w τ q.p a c ho ht ha inj
    ready r.dep.le r.centered hG vol (raw r [] q a j₀ c sys.v₀)
  obtain ⟨hH,cover,_⟩ := allH i.val
  let : Fact (p₀ G).Prime := ⟨hp'⟩
  obtain ⟨f,hf,hq⟩ := rawPrefix1532 s r.hb hr r.δ r.hδ hH cover over split (dvd l hl i.val)
  let read := fun x => reduction A m (vector (batch G) r.δ x)
  refine lower266 d q.p a c sys pr l read code f hf hq (reserveDepth d p₀ G) _ ?_ ?_ hz
  · exact vol.trans (congrArg ((batch G:ℝ) * finrank ℚ E * ·)
      (zone1547 d q.p a c (reserveDepth d p₀ G)))
  · change now d q.p c = ∅ at hn
    change q.p.old a = ∅ at hprev
    simpa only [paid266,pieceMarkers228,hn,hprev,capWindows,Calibration.windows,Finset.sum_empty,
      zero_add,zero_mul,add_zero] using hs

omit [IsGalois ℚ E] in
theorem rawZero1749 (hp : splitSequence E pr p₀) (τ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      ∀ (a : Fin q.p.A) (c : Alphabet d) (l : ℕ), l ≤ 2 * G^40 →
        |pieceNet228 d q.p sys pr l 0 a c| ≤ (G:ℝ)^(-τ) := by
  filter_upwards [rawNet1749 d sys p₀ pr cap Z C shape current hp τ] with G hn r j q a c l hl
  have h₁ := hn r j a c l hl 0 (by positivity)
  rw [zero_mul,zero_sub] at h₁
  exact abs_le.mpr ⟨h₁, (zeroUpper1747 d q.p sys pr l a c).trans (by positivity)⟩

omit [IsGalois ℚ E] in
theorem tiny1749 (hp : splitSequence E pr p₀) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      ∀ (l : ℕ), l ≤ 2 * G^40 → ∀ (a : Fin q.p.A) (c : Alphabet d),
        |pieceNet228 d q.p sys pr l 0 a c| ≤ tiny m G := by
  filter_upwards [rawZero1749 d sys p₀ pr cap Z C shape current hp m] with G hn r j q l hl a c
  have h := hn r j a c l hl
  rw [Real.rpow_neg (Nat.cast_nonneg G),Real.rpow_natCast,← one_div] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawSaturation1749
#print axioms Erdos366.Skeleton.Neutral.unmarkedTap1749
#print axioms Erdos366.Skeleton.Neutral.rawNet1749
#print axioms Erdos366.Skeleton.Neutral.rawZero1749
#print axioms Erdos366.Skeleton.Neutral.tiny1749
