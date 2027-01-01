import SK1888End
import SK1656End
import SK1650End
import SK1655End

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
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem height1622Split (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
    sharpRun1883 d sys p₀ pr cap Z C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ (j : Fin (G^2)),
    let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
    ∀ α c b z (φ : E →+* ℂ),
      ‖φ ((p.pkt α c).value b z)‖ ≤ Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4) := by
  filter_upwards [column1558Split d sys p₀ pr cap Z C shape current seq K, poly1622 C,
      (initial1514 d pr p₀ seq).2] with G hcol hCG hD r hk t ht j
  intro p α c b z φ
  let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
  let s := letter1518 d ∘ word1509Wide d p₀ t q (α,c)
  let u := picks1509Wide d t j
  let R := (initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t)
  have rep : R.Perm (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old α)) :=
    r.represented t ht j (α,c)
  have columns (l : L) : both268 d p α c l = (R.map (mark1547 l)).sum := by
    rw [(rep.map (mark1547 l)).sum_eq,List.map_append,List.sum_append,
      labels1547,labels1547,both268]
  have total : (∑ l, both268 d p α c l) ≤ (G:ℝ)^3 := by
    simp_rw [columns]
    rw [allLeaves1575]
    exact history1622 r.B s u r.t r.cond.one r.caps hCG.1 (r.cond.poly.trans hCG.2)
      (t.length+1) ht
  have hr : 1 ≤ (Module.finrank ℚ E:ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)
  have marks : (∑ l, both268 d p α c l) / (Module.finrank ℚ E:ℝ) ≤ (G:ℝ)^3 :=
    (div_le_div_of_nonneg_right total (zero_le_one.trans hr)).trans (div_le_self (by positivity) hr)
  have remaining : residual267 d q.p α c (reserveDepth d p₀ G) ≤ baseWidth1514 d pr p₀ G := by
    rw [← zone1547,← totalWidth1513Wide d p₀ t q α ⟨t.length,ht⟩ c]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hD.2.1)
  apply (hcol r hk t ht j α c z b φ).trans
  rw [Real.exp_le_exp,add_assoc]
  exact add_le_add remaining (absorb1622 r.cond.two marks)

end

section
open Erdos366.QuotientTerm
open Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 2000000
set_option maxRecDepth 17000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem shift1623Split (hp : splitSequence E pr p₀) (hc : 0 < cap)
    {I : Type} [Fintype I] [Nonempty I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)) (j : Fin (G^2)),
      let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      (∀ α c b z (φ : E →+* ℂ),
        ‖φ ((p.pkt α (i c)).value b z)‖ ≤ Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4)) →
      (∀ b ∈ Set.Icc 0 (2*(G:ℝ)^6), ∀ α c, |pieceNet228 d p sys pr l b α (i c) -
        b * chargeWidth228 d p pr l (reserveDepth d p₀ G) α (i c)| ≤ (G:ℝ)^5) →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d p i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  have : Nonempty (Alphabet d) := ⟨reserveCol187 d⟩
  filter_upwards [scales1623 d p₀ pr hp,large265 hc T,
    limit265 cap (Fintype.card I) (Module.finrank ℚ E) (Fintype.card (Alphabet d)) T he]
    with G bounds large limit
  intro r t j p i l hl hv hpacket x θ hx hθ hθ' u
  let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
  obtain ⟨hU,hD,hD',hpr⟩ := bounds
  obtain ⟨hg,hb,htop⟩ := large
  have hi : Fintype.card (Fin (G-1)) ≤ G := by rw [Fintype.card_fin]; omega
  have hm : ∀ a b, p.mix a b = ∏ k, grid1498Wide d t k (q.word a k) (q.word b k) :=
    grid1585Split d sys p₀ pr cap Z C shape current r t j
  have floor (z : Fin u.A) : u.floor z ≤ (G:ℝ)^6 + cap*(G:ℝ) :=
    sub_le_iff_le_add'.mp (abs_le.mp (rangeFloor1497Wide d p₀ t q hc z)).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := range265 u hc hi (levels1497Wide d t)
    (levelsRange1497Wide d t hc) q.word q.top hg hb
  obtain ⟨h₅,h₆⟩ := top1623 u hc hg hb floor
  have ht' : |x+θ| ≤ (G:ℝ)^6/4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hθ]
    linarith only [hx,hθ',htop]
  exact (tensor265 d p i sys pr l sys.v₀ (reserveDepth d p₀ G) (by omega) hc hi
    (levels1497Wide d t) (levelsRange1497Wide d t hc) q.word q.top (grid1498Wide d t)
    hm (entries1623 d t) (zone1497 d) (baseWidth1514 d pr p₀ G) hU hD hD' q.width
    (hpr l hl) hv h₁ h₂ (fun x' hx' => hpacket _ ⟨(h₃ x' hx').1, h₅ x' hx'⟩)
    (hpacket _ ⟨h₄.1,h₆⟩) x θ (by linarith only [hx,htop,abs_nonneg x]) ht' hθ).trans
      (limit θ hθ hθ')
theorem live1623Split (hp : splitSequence E pr p₀) (hc : 0 < cap) (K : ℝ)
    {I : Type} [Fintype I] [Nonempty I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      sharpRun1883 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      (∀ b ∈ Set.Icc 0 (2*(G:ℝ)^6), ∀ α c, |pieceNet228 d p sys pr l b α (i c) -
        b * chargeWidth228 d p pr l (reserveDepth d p₀ G) α (i c)| ≤ (G:ℝ)^5) →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d p i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  filter_upwards [height1622Split d sys p₀ pr cap Z C shape current hp K,
      shift1623Split d sys p₀ pr cap Z C shape current hp hc (I:=I) T he]
    with G height shift r hsharp t ht j p i l hl
  exact shift r t j i l hl (fun α c => height r hsharp t ht j α (i c))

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
theorem packetError1630Split (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ l : ℕ, l ≤ 2*G^40 → ∀ z ∈ Set.Icc 0 ((G:ℝ)^250),
      ∀ (a : Fin p.A) (c : Alphabet d),
        |pieceNet228 d p sys pr l z a c -
          z * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c| ≤ 6 := by
  filter_upwards [lower1886 d sys p₀ pr cap Z C shape current hp rep hc 0,
    terminalPackets1553Split d sys p₀ pr cap Z C shape current,eventually_ge_atTop 2]
    with G low top _ r t ht j p l hl z hz a c
  have err : tiny 0 G ≤ 6 := by norm_num [tiny]
  have h₁ := low r t ht j l hl z hz a c
  have h₂ : pieceNet228 d p sys pr l z a c ≤
      z * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c + 2 :=
    top r t ht j a c l z hz
  rw [abs_le]
  constructor
  · exact (show ∀ a b c : ℝ, b-c ≤ a → c ≤ 6 → -6 ≤ a-b by intros;linarith) _ _ _ h₁ err
  · linarith only [h₂]

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem uniformShift1631Split (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    {I : Type} [Fintype I] [Nonempty I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      sharpRun1883 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d p i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  filter_upwards [live1623Split d sys p₀ pr cap Z C shape current hp hc K (I:=I) T he,
    packetError1630Split d sys p₀ pr cap Z C shape current hp rep hC,
    eventually_ge_atTop 2] with G sh packet hG r sharp t ht j p i l hl
  refine sh r sharp t ht j i l hl ?_
  intro b hb a c
  have hg : (2:ℝ) ≤ G := by exact_mod_cast hG
  have hz : b ≤ (G:ℝ)^250 := calc
    b ≤ 2 * (G:ℝ)^6 := hb.2
    _ ≤ (G:ℝ) * (G:ℝ)^6 := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (G:ℝ)^7 := by ring
    _ ≤ (G:ℝ)^250 := pow_le_pow_right₀ (by linarith) (by decide)
  exact (packet r t ht j l hl b ⟨hb.1,hz⟩ a (i c)).trans
    ((show (6:ℝ) ≤ 2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hg _))

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

theorem actual1634Split (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (q : ∀ G : ℕ, Fin (G^2) → Plan d G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 d sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide d G cap)), sharpRun1883 d sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, q G j = (schedule1883 d sys p₀ pr cap Z C shape current r t j).p)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (j : Fin (G^2)) (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d (q G j) i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  filter_upwards [live,uniformShift1631Split d sys p₀ pr cap Z C shape current hp hc rep hC K
    (I:=I) T he] with G hl hu j i l hn x θ hx ht hb
  obtain ⟨r,t,hr,h,eq⟩ := hl
  rw [eq j]
  intro u
  rw [← identEq1615 E I]
  exact hu r hr t h j i l hn x θ hx ht hb

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet Erdos366.PacketCosts
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem three1634Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (q : ∀ G : ℕ, Fin (G^2) → Plan D₀ G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide D₀ G cap)), sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, q G j = (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)
    {H ε : ℝ} (hH : 0 < H) (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (j : Fin (G^2)) (l : ℕ), l ≤ 2*G^40 →
      let u := restrictTo D₀ (q G j) (spare1595 d Y₀)
      let v := restrictTo D₀ (q G j) (reduced1633 d Y₀)
      let y := restrictTo D₀ (q G j) (spare1595 d Y₀ ∘ Sum.inr)
      let b := H/(2*(G:ℝ)^2)
      let m := Fintype.card (Current d)
      let D := reserveDepth d p₀ G
      |increment u sys pr l (1 : Matrix F₀ F₀ (𝓞 E)) (fun _ => H/2) -
        H/2 * shiftSlope187 u pr l m D| ≤ ε ∧
      |increment (shiftObs187 v (H/2)) sys pr l (1 : Matrix U₀ U₀ (𝓞 E)) (fun _ => b) -
        b * shiftSlope187 v pr l m D| ≤ ε ∧
      |increment y sys pr l (1 : Matrix Y₀ Y₀ (𝓞 E)) (fun _ => H) -
        H * shiftSlope187 y pr l 0 D| ≤ ε := by
  filter_upwards [actual1634Split D₀ sys p₀ pr cap Z C shape current hp hc rep hC K q live (I:=F₀) H he,
    actual1634Split D₀ sys p₀ pr cap Z C shape current hp hc rep hC K q live (I:=U₀) H he,
    actual1634Split D₀ sys p₀ pr cap Z C shape current hp hc rep hC K q live (I:=Y₀) H he,
    eventually_ge_atTop 1] with G full part aux hg j l hl
  intro u v y b m D
  have hg' : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have hb : b ≤ H := by
    unfold b
    exact div_le_self hH.le (by nlinarith)
  have hz : |(0:ℝ)| ≤ H := by rw [abs_zero];exact hH.le
  have h₁ := full j (spare1595 d Y₀) l hl 0 (H/2) hz (by positivity) (by linarith)
  have h₂ := part j (reduced1633 d Y₀) l hl (H/2) b
    (by rw [abs_of_pos (by positivity)];linarith) (by unfold b;positivity) hb
  have h₃ := aux j (spare1595 d Y₀ ∘ Sum.inr) l hl 0 H hz hH.le le_rfl
  simp only [zero1634,fullCount1633,reducedCount1633,extraCount1633] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end

section
open Erdos366.Paths Erdos366.GroupOrder Erdos366.SingleRuns Erdos366.QuotientTerm
open Global366.GainLink.Packet
omit [IsGalois ℚ E]
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

theorem initial1635Split {cap : ℝ} {e : ℕ} (B : Board L E G (symbols1518 d) e)
    (t : List (Move1493Wide d G cap)) (j j' : Fin (G^2))
    (w : Fin (G-1) → Alphabet d) :
    let s := letter1518 d ∘ put1509 t.length w (reserveCol187 d)
    initial B s (picks1509Wide d t j) (t.length+1) =
      initial B s (picks1509Wide d t j') (t.length+1) := by
  intro s
  apply prefix_lists
  intro a ha
  refine ⟨rfl,?_⟩
  by_cases before : a.val < t.length
  · right
    have inside : a.val < t.reverse.length := by simpa only [List.length_reverse] using before
    simp only [picks1509Wide,List.getElem?_eq_getElem inside]
    rfl
  · left
    have here : t.length = a.val := by omega
    unfold s
    rw [Function.comp_apply,here,putHere1509]
    rfl

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)
    (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j j' : Fin (G^2))

include ht in
theorem prior1635Split (a : Fin (Fintype.card (words1515 d G))) :
    r.old t j a = r.old t j' a := by
  let w := (Fintype.equivFin (words1515 d G)).symm a
  let s := letter1518 d ∘ put1509 t.length w (reserveCol187 d)
  let old := fun k => (initial r.B s (picks1509Wide d t k) (t.length+1)).map
    (Erdos366.Phases.shift r.t)
  have coded (k : Fin (G^2)) : (old k).Perm (list1502 G 1 one_pos (r.old t k a)) := by
    let p := (pre1885 d sys p₀ pr cap Z C shape current r t k).p
    have rep := r.represented t ht k (a,reserveCol187 d)
    change (old k).Perm (list1502 G p.κ₀ p.pos (∅ : Labels E L) ++
        list1502 G 1 one_pos (r.old t k a)) at rep
    have empty : list1502 G p.κ₀ p.pos (∅ : Labels E L) = [] := by simp [list1502]
    rw [empty,List.nil_append] at rep
    exact rep
  have same : old j = old j' := congrArg (List.map (Erdos366.Phases.shift r.t))
    (initial1635Split d r.B t j j' w)
  exact recover1635 G ((coded j).symm.trans ((List.Perm.of_eq same).trans (coded j')))

end

section
open Erdos366.QuotientTerm
open Global366.GainLink.Packet
omit [IsGalois ℚ E]
set_option maxHeartbeats 1800000
set_option maxRecDepth 18500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)
    (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j j' : Fin (G^2))

include ht in
theorem context1635Split {I : Type} [Fintype I] (i : I → Alphabet d)
    (hi : ∀ c, ∃ b, i c = Sum.inr b) :
    restrictTo d (schedule1883 d sys p₀ pr cap Z C shape current r t j).p i =
      restrictTo d (schedule1883 d sys p₀ pr cap Z C shape current r t j').p i := by
  let p := (schedule1883 d sys p₀ pr cap Z C shape current r t j).p
  let q := (schedule1883 d sys p₀ pr cap Z C shape current r t j').p
  have old : q.old = p.old := funext
    (prior1635Split d sys p₀ pr cap Z C shape current r t ht j' j)
  have same : q = {p with κ₀ := q.κ₀, pos := q.pos, old := q.old} := rfl
  change restrictTo d p i = restrictTo d q i
  rw [same,old]
  exact (silent1635 d p i hi q.κ₀ q.pos).symm

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 540000
set_option maxRecDepth 17500
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "IdU" => (1 : Matrix U₀ U₀ (𝓞 E))

theorem common1642Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j₀ : Fin (G^2)) :
    let q := schedule1883 D₀ sys p₀ pr cap Z C shape current r t
    let u₀ := restrictTo D₀ (q j₀).p (reduced1633 d Y₀)
    ∀ j : Fin (G^2), restrictTo D₀ (q j).p (reduced1633 d Y₀) = u₀ := by
  intro q u₀ j
  refine context1635Split D₀ sys p₀ pr cap Z C shape current r t ht j j₀ (reduced1633 d Y₀) ?_
  rintro (c|b)
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

end

section
open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
open Global366.GainLink Global366.RealLocal
open Real
open scoped NumberField BigOperators
set_option maxHeartbeats 2250000
set_option maxRecDepth 18500

open Global366.GainLink.Packet
local notation "Y₀" => Extra (Padded d)

open Erdos366.QuotientTerm
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀

theorem comparison1650Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (f : ∀ G : ℕ, Fin (G^2) → Plan D₀ G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide D₀ G cap)), sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, f G j = (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)
    (upper : candidateUpper1529 D₀ sys p₀ pr cap (fun G j => XZ D₀ (f G j))) :
    let N := Count d
    ∃ (bound : ℝ) (err : ℕ → ℝ), 0 < bound ∧ Tendsto err atTop (𝓝 0) ∧
      let B := max 5 bound
      ∀ (h : Fin N → ℝ), StrictAnti h → (∀ i, 0 < h i ∧ h i < cap) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
      ∀ M : Fin (G^2) → Rows d, (∀ j, Function.Bijective (M j).mulVec ∧
        boundedEntries (M j) (exp ((G:ℝ)^2))) →
      ∀ q : Fin (G^2) → Fin N → ℕ, (∀ j, admissiblePrimes E G (q j)) →
      ∃ (R : Fin (G^2) → Matrix (Fin N) (Fin N) (𝓞 E))
        (U : Fin (G^2) → Matrix (Fin N) Y₀ (𝓞 E))
        (T : Fin (G^2) → Matrix (Fin N ⊕ Y₀) F₀ (𝓞 E)),
        (∀ j, retained1594 G (scaledMass d) (reserveDepth d p₀ G) bound (err G)
          (M j) (q j) (R j) (U j) (T j) ∧
          boundedEntries (R j) (exp (B * (G:ℝ)^3)) ∧ boundedEntries (U j) B ∧
          ∀ p : ℕ, p.Prime → Split E p → (G:ℝ)^6/2 ≤ Real.log p →
          ∀ (g : Gal(E/ℚ)) m, m < d.mesh.N →
          ∀ u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)),
          ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card L → oneLayer d p (M j) (R j) (U j) g u a cap h) ∧
        ∀ (j₀ : Fin (G^2)) (v : FinPlace E),
        (∀ l : ℕ, 1 ≤ l → l ≤ G^40 → ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ W : ScaledModel v κ,
          (∑ j, delta1614 d (M j) (q j) cap h) - (G:ℝ)^2*(ε/2) ≤
            ∑ j, contrast1649 d p₀ pr (f G) j₀ M T cap h W.testPrice l j) →
        -(∑ j, discrepancy d (XZ d (retain1595 d Y₀ (f G j))) sys p₀ pr (M j) h) /
          (G:ℝ)^2 ≤ ε := by
  intro N
  obtain ⟨bound,err,hb,ht,signed⟩ := signed1645 d sys p₀ pr cap hc f upper hp.1
  refine ⟨bound,err,hb,ht,?_⟩
  intro B h ha hh ε he
  have hε : 0 < ε/12 := by positivity
  filter_upwards [signed cap h ha hh hc le_rfl (ε/12) hε,
    three1634Split d sys p₀ pr cap Z C shape current hp hc rep hC K f live hc hε,
    eventually_gt_atTop 0] with G hs h₃ hg M hM q hq
  choose R U T data using fun j => hs j (M j) (hM j).1 (hM j).2 (q j) (hq j)
  refine ⟨R,U,T,fun j => ⟨(data j).1,(data j).2.1,(data j).2.2.1,
    (data j).2.2.2.2⟩,?_⟩
  intro j₀ v hhhot
  have hres := recover1649 d sys v p₀ pr (f G) j₀ M T cap h q (ε/2) (ε/12) hg
    (fun j l hl => ⟨(h₃ j l hl).1,(h₃ j l hl).2.1⟩) (fun j => (data j).2.2.2.1) hhhot
  exact hres.trans_eq (by ring)

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Global366.GainLink.Packet
open WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped BigOperators NumberField
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 2600000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable {I : Type} [Fintype I] {v : FinPlace E} {κ : ℝ}
theorem double1655Split (p : Plan d G) (i : I → Alphabet d)
    {e : ℝ} (he : e ≤ (batch G:ℝ) * p.out.mass * (G:ℝ)^(-2:ℝ) / 4) :
    let z := ∑ _ : Fin p.A × I, e
    (z + z) / normalizer (restrictTo d p i) ≤ (Fintype.card I:ℝ) * (G:ℝ)^(-2:ℝ) / 2 := by
  intro z
  have hn : 0 < normalizer (restrictTo d p i) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr p.many) (batch_pos G)) p.out.mass_pos
  rw [div_le_iff₀ hn]
  simp only [z,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,normalizer,restrictTo]
  have hx := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (p.A:ℝ) * Fintype.card I from by positivity)
  linarith only [hx]

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2)) (i : I → Alphabet d)
theorem coverCost1655Split (Z : ScaledModel v κ) :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
    let u := restrictTo d q.p i
    ∀ P : (Fin q.p.A × I) → Read Z.series (fun _ => u.env),
    (∀ x, (P x).Realizes (fun k =>
      ((b x.1 (i x.2)).body (Z.series.lab k)).comap (fun y => y x))) →
    ∃ c z : Family u.Ω,
      (Finset.univ.sup P).Realizes (fun k => z (Z.series.lab k)) ∧
      (u.background.read Z).Realizes (fun k => c (Z.series.lab k)) ∧
      Covers Z u.env c z (∑ _ : Fin q.p.A × I, phase1503 E r.tree G) := by
  intro q b u P hp
  exact generic1655 d Z q.p i (fun x => (b x.1 (i x.2)).body) (phase1503 E r.tree G)
    (fun x => pieceCode1505 (b x.1 (i x.2))) P hp

theorem phase1655Split :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let z := ∑ _ : Fin q.p.A × I, phase1503 E r.tree G
    (z + z) / normalizer (restrictTo d q.p i) ≤
      (Fintype.card I:ℝ) * (G:ℝ)^(-2:ℝ) / 2 := by
  intro q
  exact double1655Split d q.p i
    (Erdos366.TwoCuts.tree_bound Module.finrank_pos r.ready r.dep.le r.centered
      (Erdos366.PacketFamily.coord_card E G))

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 950000
set_option maxRecDepth 16800
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem commonOrder1656Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j₀ : Fin (G^2))
    (ρ : U₀ ≃ Fin (Fintype.card U₀)) :
    let q := schedule1883 D₀ sys p₀ pr cap Z C shape current r t
    let u := fun j => restrictTo D₀ (q j).p (reduced1633 d Y₀)
    let k := fun j => key1656 D₀ p₀ t (q j)
    ∃ o : cells229 (u j₀) U₀ ≃ Fin (Fintype.card (cells229 (u j₀) U₀)),
      (∀ α i j a b, ρ i < ρ j → o ((α,i),a) < o ((α,j),b)) ∧
      (∀ α i j a, o ((α,i),a) < o ((α,j),a) ↔ ρ i < ρ j) ∧
      ∀ j, u j = u j₀ ∧
        (∀ x y, (k j x.1.1,ρ x.1.2) < (k j y.1.1,ρ y.1.2) → o x < o y) ∧
        ∀ H b : ℝ, Antitone (fun z => (u j).floor (o.symm z).1.1 + H/2 + b) := by
  intro q u k
  obtain ⟨o,rank,ha,hc,he⟩ := array1656 D₀ ρ p₀ t (q j₀) (reduced1633 d Y₀)
  exact ⟨o,hc,he,fun j =>
    ⟨common1642Split d sys p₀ pr cap Z C shape current r t ht j₀ j,rank,ha⟩⟩

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.height1622Split
#print axioms Erdos366.Skeleton.Neutral.shift1623Split
#print axioms Erdos366.Skeleton.Neutral.live1623Split
#print axioms Erdos366.Skeleton.Neutral.packetError1630Split
#print axioms Erdos366.Skeleton.Neutral.uniformShift1631Split
#print axioms Erdos366.Skeleton.Neutral.actual1634Split
#print axioms Erdos366.Skeleton.Neutral.three1634Split
#print axioms Erdos366.Skeleton.Neutral.initial1635Split
#print axioms Erdos366.Skeleton.Neutral.prior1635Split
#print axioms Erdos366.Skeleton.Neutral.context1635Split
#print axioms Erdos366.Skeleton.Neutral.common1642Split
#print axioms Erdos366.Skeleton.Neutral.comparison1650Split
#print axioms Erdos366.Skeleton.Neutral.double1655Split
#print axioms Erdos366.Skeleton.Neutral.coverCost1655Split
#print axioms Erdos366.Skeleton.Neutral.phase1655Split
#print axioms Erdos366.Skeleton.Neutral.commonOrder1656Split
