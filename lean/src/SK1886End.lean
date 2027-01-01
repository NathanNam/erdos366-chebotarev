import SK1885End
import SK1750End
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
theorem actualRing1536Split (hp : splitSequence E pr p₀) (a : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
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
      ∃ (z : L → ↥s → ℕ) (lab : Erdos366.RingGate.Labels A b.leaf.M b.leaf.L z),
        Erdos366.JointGate.Aligned (outline shape) (Erdos366.SiteGate.offset G)
          (rootSector r.tree) m r.tag z r.tree ∧
        (∑ k, Real.log (Nat.card ↥(b.leaf.L k)) = (batch G:ℝ) * finrank ℚ E * w) ∧
        (∀ v, fraction (finrank ℚ E) * (batch G:ℝ) ≤ m v) ∧
        (∀ v, (m v:ℝ) ≤ ceiling G) ∧
        ∀ (v : FinPlace E) (T : ScaledModel v 0), T.testPrice.SameTaps sys.C →
          ∀ h : ℝ, 0 ≤ h → h ≤ (G:ℝ)^300 →
            Erdos366.RingGate.Bounds T.series (outline shape) G (rootSector r.tree)
              r.tag r.tree m h (ceiling G) lab ∧
            h * finrank ℚ E * w * Erdos366.Decay105.loss (outline shape) (finrank ℚ E) G
              ≤ (G:ℝ)^(-a) := by
  have he : 0 < finrank ℚ E := finrank_pos
  have hd := denomPos1514 d
  have hs : PrimeSet (primes1514 pr) := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact z.property
  have prime : ∀ᶠ G : ℕ in atTop, (p₀ G).Prime := hp.2.mono fun _ h => h.1
  obtain ⟨ini,run⟩ := initial1514 d pr p₀ hp
  have cut := Erdos366.Length105.thresholds (S:=primes1514 pr) (p:=p₀)
    he (digits_ratio he hd) ini
  filter_upwards [uniformRing1523 sys (outline shape) 101,run,prime,
    (Erdos366.WidthRange.rounded_sizes hd prime hp.1).2.2, cut,
    Erdos366.Decay105.uniform (outline shape) _ he a, eventually_gt_atTop (0:ℕ)]
    with G ringLaw init hprime xy cuts small hG
  intro r c₁ path q l j c i b s d₀ H A m w
  obtain ⟨hm,z,hz,hl,lp⟩ := r.prices path q l j c
  have lab : Erdos366.RingGate.Labels A b.leaf.M b.leaf.L z := by
    rw [show b.leaf.M = r.N from hm]
    exact hl
  have key : ∀ k v, (z k v:ℝ) = Erdos366.SameGate.share r.tree k * (m v:ℝ) := by
    intro k v
    rw [r.shares]
    exact hz k v
  obtain ⟨f,hf,eq⟩ := Erdos366.SameGate.half_lengths r.sep z
    (fun v => (m v:ℝ)) (fun k _ => key k)
  have fm : f = m := funext (fun v => Nat.cast_injective (R := ℝ) (eq v))
  rw [fm] at hf
  obtain ⟨k,_,hk⟩ := Erdos366.BillGate.deepest r.tree r.sep
  have dep : 0 < depth r.tree := by rw [← hk,r.level]; exact d.positive k
  have layout := Erdos366.AlignGate.aligned r.aligned r.ord r.sep r.labels₀ hf r.all dep
  have vol : ∑ k, Real.log (Nat.card ↥(b.leaf.L k)) = (batch G:ℝ)*finrank ℚ E*w :=
    Erdos366.AlignGate.volume lp d.kraft
  have lo : ∀ v, fraction (finrank ℚ E) * (batch G:ℝ) ≤ m v :=
    Erdos366.Length105.lower (E:=E) (j:=i.val) hs hprime hd (hG.trans_le xy.2) he cuts.1
  have ww : w = baseWidth1514 d pr p₀ G - (i.val:ℝ) * reserveDepth d p₀ G :=
    (totalWidth1513Wide d p₀ path q l j c).symm
  have wpos : 0 ≤ w := by
    rw [ww,← init.2.2.2.2 i.val (Nat.le_of_lt_succ i.isLt)]
    unfold Erdos366.WidthRange.reserved Erdos366.BatchGate.width
    exact add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by positivity)
      (Real.log_natCast_nonneg _))
  have wle : w ≤ 2*(G:ℝ)^100 := by
    rw [ww]
    exact (sub_le_self _ (mul_nonneg (by positivity) init.2.1)).trans cuts.2.2
  have hi := Erdos366.Length105.upper ((sum_size lab layout).symm.trans vol) cuts.2.1 wle
  refine ⟨z,lab,layout,vol,lo,hi,?_⟩
  intro v T same h hh top
  have arith : Arithmetic T.series (outline shape) G 101 (rootSector r.tree) A := by
    rw [centred_strip r.centered]
    exact ringLaw v T same _ _ _ A
  have big : 1 ≤ ceiling G :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ batch G from r.hb))
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ G from hG)))
  have lim : ceiling G ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * (G:ℝ)^(101:ℝ) := by
    rw [show (101:ℝ) = ((101:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact le_rfl
  have hn : ∀ v, 0 < m v := by
    intro v
    have hc : 0 < fraction (finrank ℚ E) := by unfold fraction; positivity
    exact Nat.cast_pos.mp ((mul_pos hc (batch_pos G)).trans_le (lo v))
  exact ⟨arith m hn _ big hi lim L r.tag z r.tree layout b.leaf.M b.leaf.L lab h hh,
    small h w hh top wpos wle⟩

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
open Erdos366.AgreeGate
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000

omit [IsGalois ℚ E] in
theorem rawIdentity1541Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (j : Fin (G^2)) (j₀ : Fin G) (hz : j₀.val = 0) :
    let q := unmarkedArray1885 d sys p₀ pr cap Z C shape current r j
    q.p.out = rootSector r.tree ∧ q.p.tag = r.tag ∧
    ∀ (a : Fin q.p.A) (c : Alphabet d),
      let i := reserveIndex1513 d (put1509 j₀.val (q.word a) c)
      now d q.p c = ∅ ∧ q.p.old a = ∅ ∧
      HEq (q.p.pkt a c) (piece1505 (r.start i)) := by
  intro q
  refine ⟨rfl,rfl,?_⟩
  intro a c i
  let p := pre1885 d sys p₀ pr cap Z C shape current r [] j
  refine ⟨unlabelled1540 d p₀ p c,rfl,?_⟩
  have hi : i = reserveIndex1513 d (word1509Wide d p₀ [] p (a,c)) := by
    dsimp only [i]
    rw [hz]
    rfl
  rw [hi]
  exact heq_of_eq (congrArg (fun b => piece1505 b)
    (pack1505 (r.start (reserveIndex1513 d (word1509Wide d p₀ [] p (a,c))))))

end

section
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
theorem rawSaturation1749Split (hp : splitSequence E pr p₀) (τ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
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
  filter_upwards [actualRing1536Split d sys p₀ pr cap Z C shape current hp (τ+1),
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
theorem rawNet1749Split (hp : splitSequence E pr p₀) (τ : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1885 d sys p₀ pr cap Z C shape current r j
      ∀ (a : Fin q.p.A) (c : Alphabet d) (l : ℕ), l ≤ 2 * G^40 → ∀ z : ℝ, z ≤ (G:ℝ)^250 →
        z * chargeWidth228 d q.p pr l (reserveDepth d p₀ G) a c -
          (G:ℝ)^(-τ) ≤ pieceNet228 d q.p sys pr l z a c := by
  filter_upwards [rawSaturation1749Split d sys p₀ pr cap Z C shape current hp (τ+1),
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
  obtain ⟨ho,ht,match₀⟩ := rawIdentity1541Split d sys p₀ pr cap Z C shape current r j j₀ rfl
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
theorem lower1886 (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let Q := schedule1883 d sys p₀ pr cap Z C shape current r t j
      ∀ l : ℕ, l ≤ 2*G^40 → ∀ z ∈ Set.Icc 0 ((G:ℝ)^250),
      ∀ (a : Fin Q.p.A) (c : Alphabet d),
        z * chargeWidth228 d Q.p pr l (reserveDepth d p₀ G) a c - tiny m G ≤
          pieceNet228 d Q.p sys pr l z a c := by
  filter_upwards [eventually_ge_atTop 3,
    rawNet1749Split d sys p₀ pr cap Z C shape current hp ((m+3:ℕ):ℝ),
    walk1885 d sys p₀ pr cap Z C shape current rep hc ((m+3:ℕ):ℝ)] with G hg init walk
  intro r t ht j Q l hl z hz a c
  obtain ⟨i,b,u,hw,h⟩ := walk r t ht j l z hz a c
  have low := init r i b u l hl z hz.2
  rw [hw] at low
  have slack := margin1750 hg ht m
  linarith only [low,h,slack]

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
theorem zero1750Split (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let Q := schedule1883 d sys p₀ pr cap Z C shape current r t j
      ∀ (l : ℕ), l ≤ 2 * G^40 → ∀ (a : Fin Q.p.A) (c : Alphabet d),
        |pieceNet228 d Q.p sys pr l 0 a c| ≤ tiny m G := by
  filter_upwards [lower1886 d sys p₀ pr cap Z C shape current hp rep hc m]
    with G low r t ht j Q l hl a c
  have h := low r t ht j l hl 0 ⟨le_rfl,by positivity⟩ a c
  rw [zero_mul,zero_sub] at h
  have upper := zeroUpper1747 d Q.p sys pr l a c
  exact abs_le.mpr ⟨h,upper.trans (by unfold tiny; positivity)⟩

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

omit [IsGalois ℚ E] in
theorem firstSign1542Split (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let Q := offers1883 d sys p₀ pr cap Z C shape current r;
      -(Count d:ℝ)*(5/(4*(G:ℝ))) ≤ basal1493 d sys p₀ pr (Q [] j) + error1493 d G := by
  filter_upwards [lower1886 d sys p₀ pr cap Z C shape current hp rep hc 1,
    eventually_gt_atTop 0] with G low hg r j
  let a := schedule1883 d sys p₀ pr cap Z C shape current r [] j
  have hi : (G:ℝ)^6 ≤ (G:ℝ)^250 :=
    pow_le_pow_right₀ (by exact_mod_cast hg) (by decide)
  have he := initialMean1538 d sys p₀ pr a hg (tiny 1 G)
    (fun l hl b c => low r [] hg j l (by omega) _ ⟨by positivity,hi⟩ b c)
  have ht : tiny 1 G ≤ 5/(4*(G:ℝ)) := by
    have gp : 0 < (G:ℝ) := by exact_mod_cast hg
    unfold tiny
    rw [pow_one]
    field_simp
    norm_num
  exact (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (Nat.cast_nonneg _))).trans
    (he.trans (le_add_of_nonneg_right (by unfold error1493; positivity)))

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actualRing1536Split
#print axioms Erdos366.Skeleton.Neutral.rawIdentity1541Split
#print axioms Erdos366.Skeleton.Neutral.rawSaturation1749Split
#print axioms Erdos366.Skeleton.Neutral.rawNet1749Split
#print axioms Erdos366.Skeleton.Neutral.lower1886
#print axioms Erdos366.Skeleton.Neutral.zero1750Split
#print axioms Erdos366.Skeleton.Neutral.firstSign1542Split
