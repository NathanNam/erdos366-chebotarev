import SK1889End
import SK1768End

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
open Erdos366.QuotientTerm
open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width)
open Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000

variable {k e : ℕ} (B : Board L E G k e) (picks : Picks G)

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)

theorem bands1751Split (current : ↥d.positiveMass → Labels E L)
    (r : Run1883 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
    (ht : t.length < G) (j : Fin (G^2)) (hg : offset1518 d ≤ G) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    oldBands d q.p (((symbols1518 d:ℝ)+1)*C) 9 := by
  intro q
  let a : Fin G := ⟨t.length,ht⟩
  let u := picks1509Wide d t j
  let W := Finset.univ.biUnion q.p.old
  have mem : ∀ z ∈ W, ∃ s : Signs G (symbols1518 d),
      entry1502 G 1 one_pos z ∈ (oldRaw1511 r.B a s u).map (Erdos366.Phases.shift r.t) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    let v := word1509Wide d p₀ t q (i,reserveCol187 d)
    let s := letter1518 d ∘ v
    have hs : s a = 0 := by
      have he : v a = reserveCol187 d := putHere1509 a (q.word i) (reserveCol187 d)
      rw [show s a = letter1518 d (v a) from rfl,he]
      rfl
    have blank : requested1510 r.B (s a) a (u a) = [] := by
      rw [hs,requestMap1511]
      simp [original1511]
      exact fun l g _ => r.B.blank (l,g)
    have rep : ((initial r.B s u (a.val+1)).map (Erdos366.Phases.shift r.t)).Perm
        (list1502 G q.p.κ₀ q.p.pos (now d q.p (reserveCol187 d)) ++
          list1502 G 1 one_pos (q.p.old i)) := r.represented t ht j (i,reserveCol187 d)
    have h := (install1510 r.B a s u).map (Erdos366.Phases.shift r.t)
    rw [blank,List.nil_append] at h
    exact ⟨s,h.mem_iff.mp (rep.mem_iff.mpr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hi,rfl⟩))))⟩
  refine ⟨bandCount1751 r.B u r.t a r.cond.one r.caps W mem,?_⟩
  intro i z hz
  obtain ⟨s,hs⟩ := mem z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩)
  have scale : q.p.κ₀ = Real.exp (r.t (site1512 r.B j a) + offset1518 d) := by
    change amplitudeAt1512Wide d r.B r.t t j (offset1518 d) = _
    rw [amplitudeAt1512Wide,dite_eq_left ht]
  rw [scale]
  exact bandRange1751 r.B u r.t a j r.cond.one r.caps hg r.cond.poly r.pl.2.1.2.1
    (share d) r.cond.pos r.cond.small z s hs

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem oldBands1751Split (current : ↥(D₀).positiveMass → Labels E L) (hc : 1 ≤ C) :
    ∃ (A : ℝ) (m : ℕ), 0 < A ∧ ∀ᶠ G : ℕ in atTop,
      ∀ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D₀ G cap)) (_ : t.length < G) (j : Fin (G^2)),
      oldBands d (separated1598 d (retain1595 d Y₀
        (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)) A m := by
  have c : 0 < C := zero_lt_one.trans_le hc
  refine ⟨((symbols1518 D₀:ℝ)+1)*C,9,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (offset1518 D₀))] with G hG
  intro r t ht j
  exact bands1751Split D₀ sys p₀ pr cap Z C shape current r t ht j hG

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000

section

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem marked1753Split {r : Run1883 d sys p₀ pr cap Z C shape current G}
    (hCG : C ≤ (G:ℝ) ∧ C*(Real.log G)^9 ≤ (G:ℝ))
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j : Fin (G^2)) :
    let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
    ∀ α c i, both268 d p α c i / (Module.finrank ℚ E:ℝ) ≤ (G:ℝ)^3 := by
  intro p α c i
  let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
  let s := letter1518 d ∘ word1509Wide d p₀ t q (α,c)
  let u := picks1509Wide d t j
  let R := (initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t)
  have rep : R.Perm (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old α)) :=
    r.represented t ht j (α,c)
  have col : both268 d p α c i = (R.map (mark1547 i)).sum := by
    rw [(rep.map (mark1547 i)).sum_eq,List.map_append,List.sum_append,
      labels1547,labels1547,both268]
  have bound : (R.map (mark1547 i)).sum ≤ (G:ℝ)^3 := by
    have hist : (R.map Erdos366.UniformStep.width).sum ≤ (G:ℝ)^3 :=
      history1622 r.B s u r.t r.cond.one r.caps hCG.1 (r.cond.poly.trans hCG.2)
        (t.length+1) ht
    rw [← allLeaves1575] at hist
    refine le_trans (Finset.single_le_sum (f:=fun l => (R.map (mark1547 l)).sum) ?_
       (Finset.mem_univ i)) hist
    intro l _
    exact List.sum_nonneg fun z hz => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      unfold mark1547
      split
      · exact Real.log_nonneg ((one_le_div x.pos).mpr x.order)
      · exact le_rfl
  have hr : 1 ≤ (Module.finrank ℚ E:ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)
  rw [col]
  exact (div_le_div_of_nonneg_right bound (zero_le_one.trans hr)).trans (div_le_self (by positivity) hr)

theorem leaf1753Split (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
    let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
    ∀ α c i b z (φ : E →+* ℂ),
      ‖φ ((p.pkt α c).leaf i b z)‖ ≤ Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4) := by
  filter_upwards [actual1558Split d sys p₀ pr cap Z C shape current seq, poly1622 C,
    (initial1514 d pr p₀ seq).2, eventually_ge_atTop 6] with G caps hCG hD hg r t ht j
  intro p α c i b z φ
  let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
  let cell := liveCell1552Split d sys p₀ pr cap Z C shape current r t j α c
  have leaf := (caps r t ht j α c i).2 (cell.leaf.f (cell.back z) i) b φ
  have hs : share d i ≤ 1 := by
    unfold share
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have remaining : residual267 d p α c (reserveDepth d p₀ G) ≤ baseWidth1514 d pr p₀ G := by
    rw [← zone1547,← totalWidth1513Wide d p₀ t q α ⟨t.length,ht⟩ c]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hD.2.1)
  have hshare := (mul_le_mul_of_nonneg_left remaining (posShare1502 d i).le).trans
    (mul_le_of_le_one_left hD.2.2.1 hs)
  have hmark := marked1753Split d sys p₀ pr cap Z C shape current (r:=r) hCG t ht j α c i
  have hslack := absorb1753 (g:=(G:ℝ)) (by exact_mod_cast hg)
  apply leaf.trans
  rw [Real.exp_le_exp,omega1558]
  linarith only [hshare,hmark,hslack]

theorem heights1753Split (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      sharpRun1883 d sys p₀ pr cap Z C shape current K r →
      ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      heights d (schedule1883 d sys p₀ pr cap Z C shape current r t j).p 3 := by
  filter_upwards [leaf1753Split d sys p₀ pr cap Z C shape current seq,
    height1622Split d sys p₀ pr cap Z C shape current seq K,
    (initial1514 d pr p₀ seq).1.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop 0] with G hj ho hW hg r hk t ht j
  have one : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have hw := (div_le_iff₀ (show 0 < (G:ℝ)^100 by positivity)).mp hW.le
  have err := pow_le_pow_right₀ one (by decide : 4 ≤ 100)
  have bound : Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4) ≤ Real.exp (3*(G:ℝ)^100) := by
    apply Real.exp_le_exp.mpr
    linarith only [hw,err]
  intro α c z b φ
  exact ⟨(ho r hk t ht j α c b z φ.toRingHom).trans bound,
    fun i => (hj r t ht j α c i b z φ.toRingHom).trans bound⟩

end

local notation "D₀" => blank1593 d (Extra (Padded d))

theorem selected1753Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀) (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G),
      sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r →
      ∀ (t : List (Move1493Wide D₀ G cap)), t.length < G → ∀ j : Fin (G^2),
      heights d (separated1598 d (retain1595 d (Extra (Padded d))
        (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)) D := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [heights1753Split D₀ sys p₀ pr cap Z C shape current seq K]
    with G hh r hk t ht j
  exact retainHeight1753 d _ (hh r hk t ht j)

end

section
open Real Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate (radius)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {η a b D : ℝ}
open Global366.GainLink.Packet

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

omit [IsGalois ℚ E] in
theorem tags1754Split (current : ↥(D₀).positiveMass → Labels E L)
    (bump : ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (log G) ≤ (G:ℝ)^(-A)) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop,
      ∀ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
      let q := separated1598 d (retain1595 d Y₀ (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)
      ∀ l, |(q.tag l).mass / q.out.mass - 1| ≤ tiny m G := by
  filter_upwards [small1754 (depth shape) m bump] with G e r t j q l
  exact (ratio1754 r.tag r.labels₀ r.aligned r.centered l (r.all l) e.1).trans e.2

end

section
open Erdos366.QuotientTerm
open Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem point1758Split (hp : splitSequence E pr p₀) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (hc : 0 < cap) (K : ℝ) {I : Type} [Fintype I] [Nonempty I] :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      sharpRun1883 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      |discrepancy230 d p i pr sys.C (center1757 d p i pr (reserveDepth d p₀ G)) l| ≤
        (Fintype.card I:ℝ) * (2*(cap*G)*((Module.finrank ℚ E:ℝ) *
          (((Fintype.card (Alphabet d):ℝ)+11)*(G:ℝ)^5)) + 12) := by
  filter_upwards [depths1758 cap hc,scales1623 d p₀ pr hp,
    height1622Split d sys p₀ pr cap Z C shape current hp K,
    packetError1630Split d sys p₀ pr cap Z C shape current hp rep hC]
    with G hdepth bounds height packet r hsharp t ht j p i l hl
  obtain ⟨hg,hlo,hhi⟩ := hdepth
  obtain ⟨hU,hD,hD',hpr⟩ := bounds
  let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
  let W := baseWidth1514 d pr p₀ G
  let J := (Fintype.card (Alphabet d):ℝ)
  let U := W + (G:ℝ)^4
  let V := W - (G:ℝ)^5
  let D := reserveDepth d p₀ G
  let B := (J+1)*(G:ℝ)^5
  let e := (Module.finrank ℚ E:ℝ)
  have hi : Fintype.card (Fin (G-1)) ≤ G := by rw [Fintype.card_fin];omega
  have hm : ∀ a b, p.mix a b = ∏ k, grid1498Wide d t k (q.word a k) (q.word b k) :=
    grid1585Split d sys p₀ pr cap Z C shape current r t j
  have lo : ∀ a, V ≤ p.width a := by
    intro a
    change _ ≤ q.p.width a
    rw [q.width]
    exact (width265 (W:=W) hi hD hD' (fun k => q.word a k ∈ zone1497 d)).1
  have hVU : V ≤ U := (sub_le_self W (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have bound := bound264 d p i pr l D V U B hD hVU (by unfold B J; positivity) lo (hpr l hl)
  have rate := bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (scale265 (J:=J) (by exact_mod_cast hg) hD' hU).2 (Nat.cast_nonneg _)) _)
  have mix := rows265 G hg hi q.word p.mix (grid1498Wide d t) hm (entries1623 d t)
  have atDepth := packet r t ht j l hl
  have high := height r hsharp t ht j
  have h := sweep1757 d p i sys pr l D (U:=U) (M:=B)
    (R:=e*((J+11)*(G:ℝ)^5)) (e:=6)
    (rangeFloor1497Wide d p₀ t q hc) (by unfold e J; positivity) (by norm_num) hhi.2
    (fun a c => high a (i c)) mix rate
    (fun a c => atDepth _ hlo a (i c)) (fun a c => atDepth _ hhi a (i c))
  rw [show (2:ℝ)*6 = 12 by norm_num] at h
  exact h

end

section
open Erdos366.QuotientTerm
open Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem all1759Split (hp : splitSequence E pr p₀) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (hc : 0 < cap) (K : ℝ) {I : Type} [Fintype I] [Nonempty I] :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      sharpRun1883 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ i : I → Alphabet d, ∃ w : Fin p.A → ℝ,
        ∀ l : ℕ, l ≤ 2*G^40 → |discrepancy230 d p i pr sys.C w l| ≤ (G:ℝ)^39 := by
  filter_upwards [point1758Split d sys p₀ pr cap Z C shape current hp rep hC hc K (I:=I),
    limit1759 (Fintype.card I) (Module.finrank ℚ E) (Fintype.card (Alphabet d)) cap
      (Nat.cast_nonneg _)] with G h lim r hs t ht j p i
  exact ⟨center1757 d p i pr (reserveDepth d p₀ G),fun l hl =>
    (h r hs t ht j i l hl).trans lim⟩

theorem endpoints1759Split (hp : splitSequence E pr p₀) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (hc : 0 < cap) (K : ℝ) {I : Type} [Fintype I] [Nonempty I] (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      sharpRun1883 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ i : I → Alphabet d, ∃ w : Fin p.A → ℝ,
        let f := discrepancy230 d p i pr sys.C w
        ∀ u : ℕ, 1 ≤ u → u ≤ k → |f u| ≤ (G:ℝ)^39 ∧ |f (G^40+u)| ≤ (G:ℝ)^39 := by
  filter_upwards [all1759Split d sys p₀ pr cap Z C shape current hp rep hC hc K (I:=I),
    eventually_ge_atTop k] with G h hg r hs t ht j p i
  obtain ⟨w,hw⟩ := h r hs t ht j i
  refine ⟨w,?_⟩
  intro f u _ hu
  have small : u ≤ G^40 := (hu.trans hg).trans (Nat.le_self_pow (by decide) _)
  exact ⟨hw u (by omega),hw _ (by omega)⟩

end

section
open Erdos366.QuotientTerm Erdos366.Paths
open Global366.GainLink.Packet
open Finset
open scoped BigOperators NumberField NNRat
omit [IsGalois ℚ E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem back1762Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (hu : ∀ m p, let c := fromFrame1505 (r.F m p);
                 ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j : Fin (G^2)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (a : Fin q.p.A) (i : Padded d) (l : L),
      squareMean d q.p a i l =
        frameMean1761 (toFrame1505 (liveCell1552Split d sys p₀ pr cap Z C shape current r t j a (.inl i))) l := by
  intro q a i l
  let v := pre1885 d sys p₀ pr cap Z C shape current r t j
  let f := word1509Wide d p₀ t v (a,.inl i)
  let g := frames1857 r.B (letter1518 d ∘ f) r.F r.M
    (toFrame1505 (r.start (reserveIndex1513 d f))) (t.length + 1)
  have h : let c := fromFrame1505 g; ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x := by
    unfold g
    rw [frames1857,dite_eq_left ht,inside1857,dite_eq_left (Nat.lt_succ_self _)]
    exact hu _ _
  exact frameMeanEq1762 (fromFrame1505 g) h l

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.GroupOrder
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem slack1762Split (seq : splitSequence E pr p₀) (m : ℕ) (D : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      ∀ (s : Signs G (symbols1518 d)) (N : ℕ), N ≤ G → ∀ (i : L) (t₀ : Fin (G+1)),
      heightAt ((G:ℝ)^10) (clock r.B s N) + (m:ℝ)*log G ≤
        share d i * (baseWidth1514 d pr p₀ G - (t₀.val:ℝ) * reserveDepth d p₀ G) + D := by
  have hs : ∀ᶠ G : ℕ in atTop, ∀ i : L, 12 / share d i ≤ (G:ℝ) :=
    eventually_all.mpr fun i =>
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have wid := widthScale1497 d p₀ pr seq (baseWidth1514 d pr p₀)
    (initial1514 d pr p₀ seq).1 (1/2) (by norm_num)
  filter_upwards [hs,wid,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (-D)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (m:ℝ))]
    with G hshare width hG hC hD hm r s N hN i t₀
  have hg : 1 ≤ (G:ℝ) := by exact_mod_cast hG
  have hgc : 0 < (G:ℝ) := zero_lt_one.trans_le hg
  have hw : ((G:ℝ)^100 / 2) ≤ baseWidth1514 d pr p₀ G - (t₀.val:ℝ) * reserveDepth d p₀ G := by
    have lo := width (baseWidth1514 d pr p₀ G - (t₀.val:ℝ) * reserveDepth d p₀ G) (by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ t₀.isLt))
        (abs_nonneg _))
    have h := (abs_le.mp lo).1
    have h' := (le_div_iff₀ (pow_pos hgc 100)).mp (le_sub_iff_add_le.mp h)
    linarith only [h']
  have ht : (clock r.B s N:ℝ) ≤ (G:ℝ)^2 := by
    have a : (clock r.B s N:ℝ) ≤ (N:ℝ) * stride r.B := by
      exact_mod_cast time_limit r.B s N
    rw [sq]
    exact a.trans (mul_le_mul (Nat.cast_le.mpr hN) ((stride1520 r.B hG r.caps).trans hC)
      (Nat.cast_nonneg _) hgc.le)
  have hs₀ := posShare1502 d i
  have hl : 12 ≤ (G:ℝ) * share d i := (div_le_iff₀ hs₀).mp (hshare i)
  have h₁ : (m:ℝ)*log G ≤ (G:ℝ)^12 := by
    have hlog := (Real.log_le_sub_one_of_pos hgc).trans (sub_le_self (G:ℝ) zero_le_one)
    refine le_trans (mul_le_mul hm hlog (log_natCast_nonneg G) hgc.le) ?_
    rw [←sq]
    exact pow_le_pow_right₀ hg (by norm_num)
  have h₂ := hD.trans (le_self_pow₀ hg (show (12:ℕ) ≠ 0 by decide))
  have h₃ : heightAt ((G:ℝ)^10) (clock r.B s N) ≤ 2*(G:ℝ)^10 * ((G:ℝ)^2 + (G:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add ht (one_le_pow₀ hg)) (by positivity)
  apply sub_le_iff_le_add.mp
  calc
    _ ≤ 12 * ((G:ℝ)^12 / 2) := by linarith only [h₁,h₂,h₃]
    _ ≤ ((G:ℝ) * share d i) * ((G:ℝ)^12 / 2) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = share d i * ((G:ℝ)^13 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (pow_le_pow_right₀ hg (by norm_num : 13 ≤ 100))
        (by norm_num : (0:ℝ) ≤ 2)).trans hw) hs₀.le

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder Global366.GainLink.Packet
open Erdos366.RawPacket Module
open scoped BigOperators NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
omit [IsGalois ℚ E] in
theorem liveMean1762Split (seq : splitSequence E pr p₀) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let p := (schedule1883 d sys p₀ pr cap Z C shape current r path j).p
    ∀ (a : Fin p.A) (c : Alphabet d) (i : L),
      frameMean1761 (toFrame1505 (liveCell1552Split d sys p₀ pr cap Z C shape current r path j a c)) i ≤
        Real.exp (2 * (omega1558 d p a c (reserveDepth d p₀ G) i + GainLink.fieldDisc E / 2 -
          Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny m G)) := by
  let D := (GainLink.fieldDisc E - Real.log (2*Real.pi*Real.exp 1))/2
  filter_upwards [scale1558Split d sys p₀ pr cap Z C shape current seq, small1762 E C m,
    slack1762Split d sys p₀ pr cap Z C shape current seq (m+1) D,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 3)]
    with G H small large hG r path hp j
  intro p a c i
  obtain ⟨one,fixed,hv,_,_⟩ := H r
  let w := residual267 d p a c (reserveDepth d p₀ G)
  let U := recorded1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) r.start current r.B r.t
    (offset1518 d) r.old
  let q := U path j
  let x₀ : Fin G := ⟨path.length,hp⟩
  let word := word1509Wide d p₀ path q (a,c)
  let b := r.start (reserveIndex1513 d word)
  let s := letter1518 d ∘ word
  let k := picks1509Wide d path j
  let N := path.length+1
  let z := frames1857 r.B s r.F r.M (toFrame1505 b) N
  have hg := Nat.zero_lt_of_lt hp
  obtain ⟨_,_,_,_,prices⟩ := r.prices path q a x₀ c
  have hx : q.p.width a + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0) = w :=
    zone1547 d p a c (reserveDepth d p₀ G)
  have hA : Erdos366.Paths.heightAt ((G:ℝ)^10) (clock r.B s N) +
      ((m+1:ℕ):ℝ)*Real.log G ≤ share d i * w + D := by
    rw [← hx,← totalWidth1513Wide d p₀ path q a x₀ c]
    exact large r s N hp i (reserveIndex1513 d word)
  have start : Erdos366.MomentProof.LogPrices E (share d i*w) (Real.log G)
      ((fromFrame1505 (toFrame1505 b)).leaf.L i) := by
    rw [pack1505,←hx]
    exact prices i
  have hn (U : Labels E L) : 0 ≤ nominal268 U i := by
    unfold nominal268
    refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact Real.log_nonneg ((one_le_div x.2.2.pos).mpr x.2.2.lt.le)
    · exact le_rfl
  have hist := history1874 r.B s k r.F r.M r.valid r.rates (toFrame1505 b) i N hp
  have hl : ((initial r.B s k N).map (Erdos366.Phases.shift r.t)).Perm
        (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old a)) :=
    r.represented path hp j (a,c)
  rw [(hl.map (mark1547 i)).sum_eq,List.map_append,List.sum_append,
    labels1547,labels1547,← both268] at hist
  have toll : (clock r.B s N:ℝ) * toll1547 E G ≤ eta1547 E C G := by
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ toll1547 E G from
      mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    have lim : (clock r.B s N:ℝ) ≤ (N:ℝ) * stride r.B := by
      exact_mod_cast time_limit r.B s N
    exact lim.trans (mul_le_mul (Nat.cast_le.mpr hp) (stride1520 r.B hg r.caps)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hbits : bits1547 z i - bits1547 (toFrame1505 b) i ≤ both268 d p a c i + tiny (m+1) G := by
    rw [sub_le_iff_le_add, add_comm _ (bits1547 _ _), ←add_assoc]
    exact hist.trans (add_le_add le_rfl (toll.trans small.1))
  have he : 1 ≤ (finrank ℚ E:ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have ep := zero_lt_one.trans_le he
  have hK : (bits1547 z i - bits1547 (toFrame1505 b) i) / (finrank ℚ E:ℝ) ≤
      both268 d p a c i / (finrank ℚ E:ℝ) + tiny (m+1) G := by
    refine (div_le_div_of_nonneg_right hbits ep.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl (div_le_self (by unfold tiny; positivity) he)
  have hM := div_nonneg (show 0 ≤ both268 d p a c i from add_nonneg (hn _) (hn _)) ep.le
  have eq : liveCell1552Split d sys p₀ pr cap Z C shape current r path j a c = fromFrame1505 z := rfl
  rw [eq,unpack1505]
  have energy := historyMean1875 r.B s k r.F r.M r.valid r.rates r.balance one fixed hv
      (toFrame1505 b) i N hp start
  refine (energy.trans (absorb1762 hG hA hK hM small.2)).trans_eq ?_
  unfold omega1558 w
  congr 1
  ring

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators NNRat
omit [IsGalois ℚ E]
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000

theorem packetMean1762Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
    (∀ b p, let c := fromFrame1505 (r.F b p); ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x) →
    ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
    let q := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
    ∀ a i l, squareMean d q a i l ≤
        Real.exp (2 * (omega d q a i l + GainLink.fieldDisc E / 2 -
          Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny m G)) := by
  filter_upwards [liveMean1762Split d sys p₀ pr cap Z C shape current seq m]
    with G h r hu t ht j
  intro q a i l
  have hv := h r t ht j a (.inl i) l
  rw [currentWidth1762 d q (hc q rfl)] at hv
  exact (back1762Split d sys p₀ pr cap Z C shape current r hu t ht j a i l).trans_le hv

local notation "D₀" => blank1593 d (Extra (Padded d))

theorem selectedMean1762Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G),
    (∀ b p, let c := fromFrame1505 (r.F b p); ∀ F : c.X → ℝ, (𝔼 z, F (c.back z)) = 𝔼 x, F x) →
    ∀ (t : List (Move1493Wide D₀ G cap)), t.length < G → ∀ j : Fin (G^2),
    let q := separated1598 d (retain1595 d (Extra (Padded d))
      (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)
    ∀ a i l, squareMean d q a i l ≤
        Real.exp (2 * (omega d q a i l + GainLink.fieldDisc E / 2 -
          Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny m G)) := by
  filter_upwards [packetMean1762Split D₀ sys p₀ pr cap Z C shape current seq hc m]
    with G h r hu t ht j
  intro q a i l
  have hv := h r hu t ht j a (padded1595 d (Extra (Padded d)) i) l
  rcases i with i|w <;> exact hv

end

section
open Erdos366.QuotientTerm
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem joint1763Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : 1 ≤ C) (K : ℝ) :
    ∃ (A : ℝ) (m : ℕ), 0 < A ∧ ∀ᶠ G : ℕ in atTop,
      ∀ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G),
      sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide D₀ G cap), t.length < G → ∀ j : Fin (G^2),
      let q := separated1598 d (retain1595 d Y₀ (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)
      oldBands d q A m ∧ heights d q A := by
  obtain ⟨A,m,hA,old⟩ := oldBands1751Split d sys p₀ pr cap Z C shape current hc
  obtain ⟨B,_,high⟩ := selected1753Split d sys p₀ pr cap Z C shape current seq K
  refine ⟨max A B,m,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [old,high] with G bands height r hk t ht j q
  constructor
  · obtain ⟨count,range⟩ := bands r t ht j
    refine ⟨count.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),?_⟩
    intro a z hz
    obtain ⟨gap,lo,hi⟩ := range a z hz
    exact ⟨gap,(one_div_le_one_div_of_le hA (le_max_left _ _)).trans lo,
      hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.log_natCast_nonneg _) _))⟩
  · intro a c z b σ
    have h := height r hk t ht j a c z b σ
    have step := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right A B)
      (by positivity : 0 ≤ (G:ℝ)^100))
    exact ⟨h.1.trans step,fun l => (h.2 l).trans step⟩

theorem firstShape1763Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀)
    (hc : 1 ≤ C) (K : ℝ)
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (q : ∀ G : ℕ, Plan d G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
      sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧ t.length < G ∧
      q G = separated1598 d (retain1595 d Y₀
        (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)) :
    ∃ (A : ℝ) (m : ℕ), 0 < A ∧ ∀ᶠ G : ℕ in atTop,
      currentBands d (q G) ∧ oldBands d (q G) A m ∧ separates d (q G) ∧ heights d (q G) A := by
  obtain ⟨A,m,hA,bound⟩ := joint1763Split d sys p₀ pr cap Z C shape current seq hc K
  refine ⟨A,m,hA,?_⟩
  filter_upwards [bound,live] with G est witness
  obtain ⟨r,t,j,hk,ht,eq⟩ := witness
  rw [eq]
  let p := (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p
  obtain ⟨bands,height⟩ := est r hk t ht j
  exact ⟨cur p rfl,bands,separates1598 d (retain1595 d Y₀ p),height⟩

end

section
open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 950000
set_option maxRecDepth 13500

open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

omit [IsGalois ℚ E] in
theorem shape1767Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (K : ℝ)
    (seq : splitSequence E pr p₀) (hC : 1 ≤ C)
    (hp : 0 < cap) (scale : Tendsto (fun G => baseWidth1514 D₀ pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (bump : ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A))
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (q : ∀ G : ℕ, Plan d G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
        sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧
        uniformRun1883 D₀ sys p₀ pr cap Z C shape current r ∧ t.length < G ∧
        q G = separated1598 d (retain1595 d Y₀
          (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)) :
    geometry d q := by
  refine shape1602 d Y₀ p₀ pr cap (baseWidth1514 D₀ pr p₀) q hp seq scale ?_ ⟨?_,?_⟩
  · filter_upwards [live] with G h
    obtain ⟨r,t,j,_,_,_,eq⟩ := h
    obtain ⟨u,hu⟩ := separateArray1601 d Y₀ p₀ cap t
      (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j)
    exact ⟨t,u,eq.trans hu⟩
  · refine firstShape1763Split d sys p₀ pr cap Z C shape current seq hC K cur q ?_
    filter_upwards [live] with G h
    obtain ⟨r,t,j,hs,_,ht,eq⟩ := h
    exact ⟨r,t,j,hs,ht,eq⟩
  · intro m
    filter_upwards [live,tags1754Split d sys p₀ pr cap Z C shape current bump m,
      selectedMean1762Split d sys p₀ pr cap Z C shape current seq cur m] with G h tag mean
    obtain ⟨r,t,j,_,hu,ht,eq⟩ := h
    rw [eq]
    intro l
    exact ⟨tag r t j l,fun a i => mean r hu t ht j a i l⟩

end

section
open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 950000
set_option maxRecDepth 13500

open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

omit [IsGalois ℚ E] in
theorem reserve1768Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (K : ℝ)
    (rep : Represents sys Z) (seq : splitSequence E pr p₀) (hC : 1 ≤ C)
    (hp : 0 < cap) (scale : Tendsto (fun G => baseWidth1514 D₀ pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (bump : ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A))
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (q : ∀ G : ℕ, Plan d G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
        sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧
        uniformRun1883 D₀ sys p₀ pr cap Z C shape current r ∧ t.length < G ∧
        q G = separated1598 d (retain1595 d Y₀
          (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)) :
    geometry d q ∧ priorReserve d sys pr q := by
  have hg := shape1767Split d sys p₀ pr cap Z C shape current K seq hC hp scale bump cur q live
  refine ⟨hg,reserve231 d sys pr q hg ?_ ?_⟩
  · intro m
    filter_upwards [live,zero1750Split D₀ sys p₀ pr cap Z C shape current seq rep hC m] with G off estimate
    obtain ⟨r,t,j,_,_,ht,eq⟩ := off
    rw [eq]
    intro l _ hl a c
    let p := (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p
    exact (congrArg abs (kept1755 d sys pr l Y₀ p 0 a c)).le.trans
      (estimate r t ht j l (by omega) a (letters1595 d Y₀ c))
  · intro k _
    have : Nonempty (Current d) := ⟨.inr (.inl 0)⟩
    filter_upwards [live,endpoints1759Split D₀ sys p₀ pr cap Z C shape current seq rep hC hp K
      (I:=Current d) k] with G off estimate
    obtain ⟨r,t,j,h,_,ht,eq⟩ := off
    rw [eq]
    let p := (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p
    let b : Current d → Alphabet d := fun x => .inr (.inr x)
    obtain ⟨w,hw'⟩ := estimate r h t ht j (letters1595 d Y₀ ∘ b)
    refine ⟨w,?_⟩
    intro f i lo hi'
    have both := hw' i lo hi'
    exact ⟨(congrArg abs (discrepancy1760 d sys pr i b Y₀ p w)).le.trans both.1,
      (congrArg abs (discrepancy1760 d sys pr (G^40+i) b Y₀ p w)).le.trans both.2⟩

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bands1751Split
#print axioms Erdos366.Skeleton.Neutral.oldBands1751Split
#print axioms Erdos366.Skeleton.Neutral.marked1753Split
#print axioms Erdos366.Skeleton.Neutral.leaf1753Split
#print axioms Erdos366.Skeleton.Neutral.heights1753Split
#print axioms Erdos366.Skeleton.Neutral.selected1753Split
#print axioms Erdos366.Skeleton.Neutral.tags1754Split
#print axioms Erdos366.Skeleton.Neutral.point1758Split
#print axioms Erdos366.Skeleton.Neutral.all1759Split
#print axioms Erdos366.Skeleton.Neutral.endpoints1759Split
#print axioms Erdos366.Skeleton.Neutral.back1762Split
#print axioms Erdos366.Skeleton.Neutral.slack1762Split
#print axioms Erdos366.Skeleton.Neutral.liveMean1762Split
#print axioms Erdos366.Skeleton.Neutral.packetMean1762Split
#print axioms Erdos366.Skeleton.Neutral.selectedMean1762Split
#print axioms Erdos366.Skeleton.Neutral.joint1763Split
#print axioms Erdos366.Skeleton.Neutral.firstShape1763Split
#print axioms Erdos366.Skeleton.Neutral.shape1767Split
#print axioms Erdos366.Skeleton.Neutral.reserve1768Split
