import SK1885End
import SK1874End
import SK1875End
import SK1558End
import SK1553Packets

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
theorem actual1547Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (path : List (Move1493Wide d G cap)) (hp : path.length < G) (j : Fin (G^2)) :
    let p := (offers1883 d sys p₀ pr cap Z C shape current r path j).p
    ∀ (a : Fin p.A) (c : Alphabet d),
      let w := residual267 d p a c (reserveDepth d p₀ G)
      0 ≤ w ∧ ∃ A : L → Finset (Fin (batch G) → 𝓞 E),
        (∀ i z, leafVector267 d p a c i z ∈ A i) ∧
        ∀ i, Real.log (A i).card / (batch G:ℝ) ≤
          finrank ℚ E * share d i * w + both268 d p a c i + eta1547 E C G := by
  intro p a c w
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
  let out := fromFrame1505 z
  have hg := Nat.zero_lt_of_lt hp
  obtain ⟨_,_,_,_,prices⟩ := r.prices path q a x₀ c
  have base (i : L) : Real.log (Nat.card ↥(b.leaf.L i)) =
      (batch G:ℝ)*finrank ℚ E*(share d i*w) := by
    dsimp only [w]
    rw [← zone1547]
    exact (prices i).2.2.1
  have hw : 0 ≤ w := by
    obtain ⟨i,_,_⟩ := Erdos366.BillGate.deepest r.tree r.sep
    have pos : 0 < Real.log (Nat.card ↥(b.leaf.L i)) := (prices i).2.1
    rw [base i] at pos
    have hs := r.cond.pos i
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hs.le h.le))) pos
  let : ∀ i, Fintype ↥(out.leaf.L i) := out.leaf.fin
  let A := fun i => (out.leaf.L i).toFinset
  refine ⟨hw,A,?_,?_⟩
  · intro i y
    exact Set.mem_toFinset.mpr (out.leaf.f (out.back y) i).property
  intro i
  have h0 : bits1547 (toFrame1505 b) i = finrank ℚ E * share d i * w := by
    rw [bits1547,pack1505,base,div_eq_iff (batch_pos G).ne']
    ring
  have hv := history1874 r.B s k r.F r.M r.valid r.rates (toFrame1505 b) i N hp
  have hl : ((initial r.B s k N).map (Erdos366.Phases.shift r.t)).Perm
        (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old a)) :=
    r.represented path hp j (a,c)
  rw [h0,(hl.map (mark1547 i)).sum_eq,List.map_append,List.sum_append,
    labels1547,labels1547,← both268] at hv
  have card : (A i).card = Nat.card ↥(out.leaf.L i) := by
    rw [Nat.card_eq_fintype_card]
    exact Set.toFinset_card _
  rw [card]
  refine hv.trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ toll1547 E G from
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have lim : (clock r.B s N:ℝ) ≤ (N:ℝ) * stride r.B := by
    exact_mod_cast time_limit r.B s N
  exact lim.trans (mul_le_mul (Nat.cast_le.mpr hp) (stride1520 r.B hg r.caps)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end

section
open Erdos366.QuotientTerm Global366.GainLink.Packet
open Erdos366.UniformStep (grain pad grain_le pad_budget)
open scoped BigOperators NumberField
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem vector1547Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (path : List (Move1493Wide d G cap)) (hp : path.length < G) (j : Fin (G^2)) :
    let p := (offers1883 d sys p₀ pr cap Z C shape current r path j).p
    ∀ (a : Fin p.A) (c : Alphabet d),
      vectorCost267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
        p.out.mass * (Module.finrank ℚ E * residual267 d p a c (reserveDepth d p₀ G)
          + (Fintype.card L:ℝ) * eta1547 E C G)) := by
  intro p a c
  obtain ⟨hw,A,hc,ha⟩ := actual1547Split d sys p₀ pr cap Z C shape current r path hp j a c
  have hm (i : L) : (p.tag i).mass / p.out.mass ≤ 1 + 0 := by
    rw [add_zero,div_le_one p.out.mass_pos]
    exact r.mass i
  have hC := zero_le_one.trans r.cond.one
  have he : 0 ≤ eta1547 E C G := by unfold eta1547 toll1547 grain; positivity
  have h := vectorWidth268 d p a c A (reserveDepth d p₀ G) 0 (eta1547 E C G) hw he hm hc ha
  simpa only [zero_mul,zero_add,add_zero,one_mul] using h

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

variable (r : Run1883 d sys p₀ pr cap Z C shape current G) {K : ℝ}

def liveCell1552Split :=
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  arr1864 d r.B (letter1518 d) r.F r.M start p₀
    (pre1885 d sys p₀ pr cap Z C shape current r)

omit [IsGalois ℚ E] in
theorem frameBound1552Split (h : sharpRun1883 d sys p₀ pr cap Z C shape current K r)
    (f : Fin G → Alphabet d) (n : ℕ) :
    sharpFrame1552 K (frames1857 r.B (letter1518 d ∘ f) r.F r.M
      (toFrame1505 (r.start (reserveIndex1513 d f))) n) := by
  induction n with
  | zero =>
    rw [frames1857,sharpFrame1552,pack1505]
    exact h.2.2.2.2.1 _
  | succ n ih =>
    rw [frames1857]
    split
    · rw [inside1857,dite_eq_left (Nat.lt_succ_self _)]
      exact h.2.2.2.2.2 _ _
    · exact ih

omit [IsGalois ℚ E] in
theorem liveBound1552Split (h : sharpRun1883 d sys p₀ pr cap Z C shape current K r)
    (t : List (Move1493Wide d G cap)) (j : Fin (G^2)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (a : Fin q.p.A) (c : Alphabet d) (w : L → ℝ) (h₀ : ℝ),
      let b := liveCell1552Split d sys p₀ pr cap Z C shape current r t j a c
      (∀ l, 3*(Real.log G)^3 + (h₀ + w l) ∈ capSet1552 b.leaf l) →
      ∀ y i (σ : E →+* ℂ), ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (Erdos366.ShadowHeight.total w r.tree + ((nodes r.tree:ℝ)+1)*h₀ +
          Erdos366.SameGate.lossFactor (nodes r.tree) (finrank ℚ E) K (primes1514 pr)
            * (Real.log G)^5) := by
  intro q a c w h₀ b hw y i σ
  let v := pre1885 d sys p₀ pr cap Z C shape current r t j
  let f := word1509Wide d p₀ t v (a,c)
  have hb : sharp1552 K b.leaf r.tree b.out :=
    frameBound1552Split d sys p₀ pr cap Z C shape current r h f (t.length + 1)
  have bound := hb (primes1514 pr) (p₀ G) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    (fun l => h₀ + w l) hw y i σ
  rw [Erdos366.FiniteShadow.shift] at bound
  exact bound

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
open Erdos366.UniformStep (grain pad grain_le pad_budget)
set_option maxRecDepth 22000
set_option maxHeartbeats 12500000

omit [IsGalois ℚ E] in
theorem terminalPackets1553Split :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let p := (offers1883 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (a : Fin p.A) (c : Alphabet d) (l : ℕ) (h : ℝ), h ∈ Set.Icc 0 ((G:ℝ)^250) →
        pieceNet228 d p sys pr l h a c ≤ h * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c + 2 := by
  filter_upwards [priceLimit1553 (L:=L) (E:=E) C] with G limit r t ht j p a c l h hh
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  let U := pre1885 d sys p₀ pr cap Z C shape current r
  let b := arr1864 d r.B (letter1518 d) r.F r.M start p₀ U t j a c
  have widths := vector1547Split d sys p₀ pr cap Z C shape current r t ht j a c
  have hcost := terminalPiece1546 d p a c h sys pr l b rfl rfl HEq.rfl
    r.ord r.labels₀ r.ready r.dep.le r.centered (reserveDepth d p₀ G)
    ((Fintype.card L:ℝ) * eta1547 E C G) hh widths
  exact hcost.trans (add_le_add le_rfl (limit h hh))

end

section
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 3400000
set_option maxRecDepth 12600

omit [IsGalois ℚ E]
open Global366.GainLink.Packet

variable (p : Plan d G) (b : Fin (batch G))

theorem moment1556Split (w : Fin p.A × Alphabet d → ℝ) (h : ℝ)
    (hb : ∀ (i : Fin p.A × Alphabet d) y (σ : E →+* ℂ),
      ‖σ ((p.pkt i.1 i.2).value b y)‖ ≤ w i * Real.exp h) :
    ∀ σ i, (𝔼 x, ‖output1556 d p b σ i x‖^2) ≤ (w i * Real.exp h)^2 := by
  intro σ i
  exact Finset.expect_le Finset.univ_nonempty fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb i x σ) 2

open Module Erdos366.QuotientTerm Erdos366.ShadowGate Erdos366.ShadowHeight Erdos366.SameGate
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G) {K : ℝ}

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
theorem scale1558Split (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      1 ≤ (G:ℝ)^10 ∧ log (fieldCost E) ≤ (G:ℝ)^10 ∧ top (symbols1518 d) (log G) ≤ (G:ℝ)^10 ∧
      eta1547 E C G ≤ 1 ∧
      ∀ (s : Signs G (symbols1518 d)) (N : ℕ), N ≤ G → ∀ (i : L) (t₀ : Fin (G+1)),
      heightAt ((G:ℝ)^10) (clock r.B s N) ≤
        share d i * (baseWidth1514 d pr p₀ G - (t₀.val:ℝ) * reserveDepth d p₀ G)
    := by
  have hs : ∀ᶠ G : ℕ in atTop, ∀ i : L, 8 / share d i ≤ (G:ℝ) :=
    eventually_all.mpr fun i =>
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have wid := widthScale1497 d p₀ pr seq (baseWidth1514 d pr p₀)
    (initial1514 d pr p₀ seq).1 (1/2) (by norm_num)
  filter_upwards [hs,wid,tiny1547 E 1 C,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (log (fieldCost E)))]
    with G hshare width tiny hG hC hF r
  have hg : 1 ≤ (G:ℝ) := by exact_mod_cast hG
  have hgc : 0 < (G:ℝ) := zero_lt_one.trans_le hg
  refine ⟨one_le_pow₀ hg, hF.trans (le_self_pow₀ hg (by decide)),
    r.cond.poly.trans (Erdos366.UniformStep.poly_bound hg (zero_le_one.trans r.cond.one) hC 9),
    ?_,?_⟩
  · have ht := tiny 1 ⟨zero_le_one, one_le_pow₀ hg⟩
    rw [one_mul,one_mul] at ht
    exact ht.trans (div_le_self zero_le_one (one_le_pow₀ hg))
  intro s N hN i t₀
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
  have hl : 8 ≤ (G:ℝ) * share d i := (div_le_iff₀ hs₀).mp (hshare i)
  calc
    heightAt ((G:ℝ)^10) (clock r.B s N) ≤ 2*(G:ℝ)^10 * ((G:ℝ)^2 + (G:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add ht (one_le_pow₀ hg)) (by positivity)
    _ = 8 * ((G:ℝ)^12 / 2) := by ring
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
theorem actual1558Split (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let p := (schedule1883 d sys p₀ pr cap Z C shape current r path j).p
    ∀ (a : Fin p.A) (c : Alphabet d) (i : L),
      3*(Real.log G)^3 + (2 + omega1558 d p a c (reserveDepth d p₀ G) i) ∈
        capSet1552 (liveCell1552Split d sys p₀ pr cap Z C shape current r path j a c).leaf i := by
  filter_upwards [scale1558Split d sys p₀ pr cap Z C shape current seq] with G H r path hp j
  intro p a c i
  obtain ⟨one,fixed,hv,eta,large⟩ := H r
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
  have hA : Erdos366.Paths.heightAt ((G:ℝ)^10) (clock r.B s N) ≤ share d i * w := by
    rw [← hx,← totalWidth1513Wide d p₀ path q a x₀ c]
    exact large s N hp i (reserveIndex1513 d word)
  have start : 3*(Real.log G)^3 + share d i*w ∈ capSet1552 (fromFrame1505 (toFrame1505 b)).leaf i := by
    rw [pack1505,add_comm,←hx]
    exact Erdos366.SameGate.letter_bound E (prices i)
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
  have hbits : bits1547 z i - bits1547 (toFrame1505 b) i ≤ both268 d p a c i + 1 := by
    rw [sub_le_iff_le_add, add_comm _ (bits1547 _ _), ←add_assoc]
    exact hist.trans (add_le_add le_rfl (toll.trans eta))
  exact absorb1558 z i (by unfold Erdos366.Paths.heightAt; positivity) hA
    (show 0 ≤ both268 d p a c i from add_nonneg (hn _) (hn _)) hbits
    (by
      obtain ⟨u,_,uz⟩ := history1873 r.B s k r.F r.M r.valid r.rates r.balance one fixed hv
        (toFrame1505 b) i N hp
      intro σ y j₀
      obtain ⟨x,hx,hy⟩ := uz y j₀ σ
      refine ⟨x,hx,hy.trans ?_⟩
      rw [Real.exp_add (3*(Real.log G)^3 + share d i * w)]
      exact (mul_le_mul_of_nonneg_left (start.2 (u y) j₀ σ)
        (Real.exp_pos _).le).trans_eq (mul_comm _ _))

end

section
open Erdos366.QuotientTerm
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

open Erdos366.ShadowGate

omit [IsGalois ℚ E] in
theorem output1558Split (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G) (K : ℝ),
    sharpRun1883 d sys p₀ pr cap Z C shape current K r →
    ∀ (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z C shape current r path j
    ∀ (a : Fin q.p.A) (c : Alphabet d) y i (σ : E →+* ℂ),
      ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (Erdos366.ShadowHeight.total (omega1558 d q.p a c (reserveDepth d p₀ G)) r.tree +
        ((nodes r.tree:ℝ)+1)*2 + Erdos366.SameGate.lossFactor (nodes r.tree) (finrank ℚ E)
          K (primes1514 pr) * (Real.log G)^5) := by
  filter_upwards [actual1558Split d sys p₀ pr cap Z C shape current seq] with G h r K hk path hp j
  intro q a c
  exact liveBound1552Split d sys p₀ pr cap Z C shape current r hk path j a c
    (omega1558 d q.p a c (reserveDepth d p₀ G)) 2 (h r path hp j a c)

omit [IsGalois ℚ E] in
theorem uniform1558Split (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
    sharpRun1883 d sys p₀ pr cap Z C shape current K r →
    ∀ (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z C shape current r path j
    ∀ (a : Fin q.p.A) (c : Alphabet d) y i (σ : E →+* ℂ),
      ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (Erdos366.ShadowHeight.total (omega1558 d q.p a c (reserveDepth d p₀ G)) shape +
          (G:ℝ)^(1/8:ℝ)) := by
  filter_upwards [output1558Split d sys p₀ pr cap Z C shape current seq,
    poly1558 (((nodes shape:ℝ)+1)*2)
      (Erdos366.SameGate.lossFactor (nodes shape) (finrank ℚ E) K (primes1514 pr))]
    with G h small r hk path hp j
  intro q a c y i σ
  have hb := h r K hk path hp j a c y i σ
  obtain ⟨h₁,h₂⟩ := aligned1558 r.aligned (omega1558 d q.p a c (reserveDepth d p₀ G))
  rw [h₁,h₂,add_assoc] at hb
  exact hb.trans (Real.exp_le_exp.mpr (add_le_add le_rfl small))

open Erdos366.ShadowHeight Erdos366.RawPacket Module

omit [IsGalois ℚ E] in
theorem column1558Split (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
    sharpRun1883 d sys p₀ pr cap Z C shape current K r →
    ∀ (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z C shape current r path j
    ∀ (a : Fin q.p.A) (c : Alphabet d) y i (σ : E →+* ℂ),
      ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (residual267 d q.p a c (reserveDepth d p₀ G) +
          (∑ i, both268 d q.p a c i)/(finrank ℚ E:ℝ) +
          (G:ℝ)^(1/8:ℝ)) := by
  filter_upwards [uniform1558Split d sys p₀ pr cap Z C shape current seq K] with G h r hk path hp j
  intro q a c y i σ
  have hb := h r hk path hp j a c y i σ
  have ht := (aligned1558 r.aligned (omega1558 d q.p a c (reserveDepth d p₀ G))).2
  rw [←ht,total1558 d r.sep r.all r.shares] at hb
  exact hb

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual1547Split
#print axioms Erdos366.Skeleton.Neutral.vector1547Split
#print axioms Erdos366.Skeleton.Neutral.liveCell1552Split
#print axioms Erdos366.Skeleton.Neutral.frameBound1552Split
#print axioms Erdos366.Skeleton.Neutral.liveBound1552Split
#print axioms Erdos366.Skeleton.Neutral.terminalPackets1553Split
#print axioms Erdos366.Skeleton.Neutral.moment1556Split
#print axioms Erdos366.Skeleton.Neutral.scale1558Split
#print axioms Erdos366.Skeleton.Neutral.actual1558Split
#print axioms Erdos366.Skeleton.Neutral.output1558Split
#print axioms Erdos366.Skeleton.Neutral.uniform1558Split
#print axioms Erdos366.Skeleton.Neutral.column1558Split
