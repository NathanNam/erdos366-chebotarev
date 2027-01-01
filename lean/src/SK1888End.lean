import SK1886End
import SK1887End
import SK1597Witness
import SK1589End
import SK1591End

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
theorem stop1531Split (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G) (lo hi : ℝ),
      let Q := offers1883 d sys p₀ pr cap Z C shape current r
      (∀ j, lo ≤ basal1493 d sys p₀ pr (Q [] j) + error1493 d G) →
      (∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi) →
      ∃ s : List (Move1493Wide d G cap), s.length < G ∧
        ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
          discrepancy d (XZ d (Q s j).p) sys p₀ pr M h ≤ (hi-lo)/G + error1493 d G := by
  filter_upwards [steps1883 d sys p₀ pr cap Z C shape current rep hc,
    eventually_gt_atTop 0] with G steps hG
  intro r lo hi Q first last
  apply selectLevel1493Wide d sys p₀ pr cap Q hG
  constructor
  · intro u h
    cases u with
    | nil => simp only [List.length_nil] at h; omega
    | cons i t => exact last i t h
  · intro u h j
    cases u with
    | nil => exact first j
    | cons i t => exact steps r i t h j

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem exposure1575Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (t : List (Move1493Wide d G cap)) (ht : t.length + 1 = G) (j : Fin (G^2)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d),
      (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
        fillers1575 r.B / (Module.finrank ℚ E:ℝ) +
        ((∑ k, activeMass1557 d (q.word x.1 k)) + activeMass1557 d x.2) := by
  intro q x
  have hp : t.length < G := ht.le
  let w := word1509Wide d p₀ t q x
  let s := letter1518 d ∘ w
  let j₀ := picks1509Wide d t j
  let R := (initial r.B s j₀ G).map (Erdos366.Phases.shift r.t)
  have hrep : R.Perm (list1502 G q.p.κ₀ q.p.pos (now d q.p x.2) ++
      list1502 G 1 one_pos (q.p.old x.1)) := by
    have aux : ((initial r.B s j₀ (t.length+1)).map (Erdos366.Phases.shift r.t)).Perm
        (list1502 G q.p.κ₀ q.p.pos (now d q.p x.2) ++ list1502 G 1 one_pos (q.p.old x.1)) :=
      r.represented t hp j x
    rw [ht] at aux
    exact aux
  have columns (l : L) : both268 d q.p x.1 x.2 l = (R.map (mark1547 l)).sum := by
    rw [(hrep.map (mark1547 l)).sum_eq,List.map_append,List.sum_append,
      labels1547,labels1547,both268]
  have single (c : Alphabet d) :
      ((original1511 r.B (letter1518 d c)).map width).sum / (Module.finrank ℚ E:ℝ) =
        activeMass1557 d c := by
    have hmark := (r.translated c).map width
    rw [hmark.sum_eq,← allLeaves1575]
    simp_rw [labels1547]
    exact massActive1575 d q.p (hc q.p rfl) c
  simp_rw [columns]
  rw [allLeaves1575,history1575,add_div,Finset.sum_div]
  apply congrArg (fun u : ℝ => fillers1575 r.B / (Module.finrank ℚ E:ℝ) + u)
  trans ∑ a, activeMass1557 d (w a)
  · exact Finset.sum_congr rfl fun a _ => single (w a)
  exact putSum1509 (G:=G) ⟨t.length,hp⟩ (q.word x.1) x.2 (activeMass1557 d)

omit [IsGalois ℚ E] in
theorem terminal1575Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (t : List (Move1493Wide d G cap)) (ht : t.length + 1 = G) (j : Fin (G^2)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let F := baseWidth1514 d pr p₀ G + fillers1575 r.B / (Module.finrank ℚ E:ℝ)
    ∀ (x : Fin q.p.A × Alphabet d),
      residual267 d q.p x.1 x.2 (reserveDepth d p₀ G) +
        (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
          Real.log (scale1557 d p₀ t q F x) := by
  intro q F x
  have h := exposure1575Split d sys p₀ pr cap Z C shape current r hc t ht j x
  change (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
    fillers1575 r.B / (Module.finrank ℚ E:ℝ) +
      ((∑ k, activeMass1557 d (q.word x.1 k)) + activeMass1557 d x.2) at h
  have old (k : Fin (G-1)) : k.val < t.length := k.isLt.trans_eq (by omega)
  rw [logScale1557,zone1547,h]
  simp only [ite_eq_left (old _),F,add_sub_cancel_left,add_assoc]

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem column1575Split (seq : splitSequence E pr p₀) (K : ℝ)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
    sharpRun1883 d sys p₀ pr cap Z C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)), t.length + 1 = G → ∀ (j : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let F := baseWidth1514 d pr p₀ G + fillers1575 r.B / (Module.finrank ℚ E:ℝ)
    ∀ (b : Fin (batch G)) (σ : E →+* ℂ) (x : Fin q.p.A × Alphabet d) (y : (q.p.pkt x.1 x.2).Ω),
      ‖σ ((q.p.pkt x.1 x.2).value b y)‖ ≤
        scale1557 d p₀ t q F x * Real.exp ((G:ℝ)^(1/8:ℝ)) := by
  filter_upwards [column1558Split d sys p₀ pr cap Z C shape current seq K] with G hv r hk t ht j
  intro q F b σ x y
  have h := hv r hk t ht.le j x.1 x.2 y b σ
  have hi := terminal1575Split d sys p₀ pr cap Z C shape current r hc t ht j x
  rw [hi,Real.exp_add,Real.exp_log (posScale1557 d p₀ t q F x)] at h
  exact h

end

section
open Global366.GainLink.Packet
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.CoordinateGate Erdos366.MarkerGate
open Erdos366.RingGate Erdos366.Product
open MeasureTheory Set
open scoped NumberField BigOperators
set_option maxHeartbeats 620000
set_option maxRecDepth 18000

open Erdos366.SourceCost Erdos366.Paths
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G)
  (t : List (Move1493Wide d G cap)) (j : Fin (G^2))
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

theorem supply1576Split (hg : 0 < G) (hd : 40*depth shape ≤ G) (hκ : 0 < κ) :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
    ∃ P : (Fin q.p.A × Alphabet d) → Read Z.series (fun _ => (XZ d q.p).env),
    (∀ x, (P x).Realizes (fun i =>
      ((b x.1 x.2).body (Z.series.lab i)).comap (fun u => u x))) ∧
    ∀ {J : Type} [Finite J] (g : J → Gal(E/ℚ)) (D : J → Band)
      (k : J → ℕ) (active : J → Fin q.p.A × Alphabet d → Prop)
      (H : ℝ), 0 ≤ H → H ≤ (G:ℝ)^300 / 3^depth r.tree →
    (∀ i x, active i x → ∃ (w : L → ℕ) (B : L → Band),
      k i ≤ Erdos366.CoordinateGate.total w r.tree ∧
      Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
      ∀ l, 0 < w l → physical1576 d (g i) q.p x.1 x.2 l (B l) ∧
        Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Icc (B l).lo (B l).hi ∧ w l = 1) →
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ m s : ℕ,
    max 1 (Fintype.card L) + N - 1 ≤ m → m < s → N ≤ v.resPrime.val^(s-m) →
    (∀ i, (D i).hi*H ≤ top v.resPrime N m s) ∧
    ∀ R : Read Z.series (fun _ => (XZ d q.p).env),
    (∀ x, P x ≤ R) → (XZ d q.p).markers.read Z ≤ R →
    ∀ i x, active i x → ∀ h, jet1559 (XZ d q.p) Z (g i) (k i) m s (D i) H
      ((XZ d q.p).value x.1 h x.2) ≤ R := by
  intro q b
  let V := Fin q.p.A × Alphabet d
  let F (x : V) : (XZ d q.p).Ω → (b x.1 x.2).Y := fun u => u x
  have hf (x : V) : (XZ d q.p).env.Local (b x.1 x.2).B (F x) :=
    fun _ _ _ e => e x
  obtain ⟨small,pad⟩ := fit_padding hg r.ready.1 hd
  have down : Downward G r.tree d.depth :=
    down_tree r.aligned r.centered r.ord r.sep r.all (fun l => congrFun r.level l)
       small (by rw [r.dep];exact pad)
  choose P hP using fun x : V =>
    realize1576 Z (hf x) (account_of_formed (b x.1 x.2).valid)
  refine ⟨P,hP,?_⟩
  intro J fin g D k active H hH hU cover
  obtain ⟨n,hn,budget⟩ := precision v.resPrime 0 (fun i => (D i).hi*H)
  have readings : ∀ᶠ N : ℕ in atTop, ∀ (i : J) (x : V), active i x →
      ∀ m s : ℕ, max 1 (Fintype.card L) + N - 1 ≤ m → m < s → N ≤ v.resPrime.val^(s-m) →
      ∀ R : Read Z.series (fun _ => (XZ d q.p).env),
      P x ≤ R → (XZ d q.p).markers.read Z ≤ R →
      ∀ h, jet1559 (XZ d q.p) Z (g i) (k i) m s (D i) H
        ((XZ d q.p).value x.1 h x.2) ≤ R := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro x
    by_cases h : active i x
    · obtain ⟨w,B,hk,hs,hc⟩ := cover i x h
      have step := joint1576 d Z (g i) (b x.1 x.2) q.p x.1 x.2 (F x) (hf x) rfl rfl
          (fun _ _ _ => rfl) (fun _ _ => rfl) r.ord r.labels₀ down (D i) w B H
          (k i) hκ hH hU hk hs hc
      exact step.mono fun N t₀ _ m s hm hs' hms R =>
        (t₀.2 m s hm hs' hms).2 (P x) R (hP x)
    · exact Eventually.of_forall fun _ u => (h u).elim
  filter_upwards [eventually_ge_atTop n,readings] with N hN hread
  refine ⟨hn.trans hN,?_⟩
  intro m s hm hs hms
  exact ⟨((budget N hN m).2 s hms).2,
    fun R hle hmark i x hx => hread i x hx m s hm hs hms R (hle x) hmark⟩

end

section
open Erdos366.QuotientTerm Erdos366.Paths Erdos366.SingleRuns Erdos366.RegisterGate
open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
open Real Module
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000

omit [IsGalois ℚ E]

theorem moment1578Split (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (F : ℝ)
    (h : ∀ (b : Fin (batch G)) (σ : E →+* ℂ) (x : Fin q.p.A × Alphabet d)
      (y : (q.p.pkt x.1 x.2).Ω),
      ‖σ ((q.p.pkt x.1 x.2).value b y)‖ ≤
        scale1557 d p₀ t q F x * Real.exp ((G:ℝ)^(1/8:ℝ))) :
    ∀ b σ x, (𝔼 y, ‖output1556 d q.p b σ x y‖^2) ≤
      (scale1557 d p₀ t q F x * Real.exp ((G:ℝ)^(1/8:ℝ)))^2
    := by
  intro b
  exact moment1556Split d q.p b (scale1557 d p₀ t q F) ((G:ℝ)^(1/8:ℝ))
    (fun x y σ => h b σ x y)

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem depth1578Split (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
      let W := baseWidth1514 d pr p₀ G
      let F := W + fillers1575 r.B / (finrank ℚ E:ℝ)
      W ≤ F ∧
      ∀ (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
        (i : Move1493Wide d G cap), t.length = G-1 →
      ∀ l : ℕ, l ≤ G^40 → ∀ σ z,
        0 ≤ depth1557 d p₀ t q i z F σ + (G:ℝ)^(1/8:ℝ) - Real.log (modulus pr l) ∧
        ModO.repConstant (RingOfIntegers.basis E) * (r.p:ℝ)^(max 1 (Fintype.card L)) ≤
          Real.exp (depth1557 d p₀ t q i z F σ + (G:ℝ)^(1/8:ℝ) - Real.log (modulus pr l)) := by
  filter_upwards [depthLower1571 d pr p₀ seq (initial1514 d pr p₀ seq).1] with G H r
  intro W F
  have hF : W ≤ F := le_add_of_nonneg_right (div_nonneg (fillersNonneg1578 r.B)
    (Nat.cast_nonneg _))
  refine ⟨hF,?_⟩
  intro t q i ht l hl σ z
  obtain ⟨_,_,_,_,_,_,_,upper⟩ := r.joint
  obtain ⟨hD,hZ⟩ := H t q i ht r.p upper l hl F hF σ z
  have corr : depth1557 d p₀ t q i z F σ - Real.log (modulus pr l) ≤
      depth1557 d p₀ t q i z F σ + (G:ℝ)^(1/8:ℝ) - Real.log (modulus pr l) :=
    sub_le_sub (le_add_of_nonneg_right (by positivity)) le_rfl
  exact ⟨hD.trans corr,hZ.trans (Real.exp_le_exp.mpr corr)⟩

end

section
open Erdos366.QuotientTerm Erdos366.SingleRuns
open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
open Module
set_option maxHeartbeats 7800000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem prices1578Split (seq : splitSequence E pr p₀) (K : ℝ)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
    sharpRun1883 d sys p₀ pr cap Z C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)), t.length = G-1 → ∀ (j : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let W := baseWidth1514 d pr p₀ G
    let F := W + fillers1575 r.B / (finrank ℚ E:ℝ)
    let h := (G:ℝ)^(1/8:ℝ)
    W ≤ F ∧
    (∀ b σ x, (𝔼 y, ‖output1556 d q.p b σ x y‖^2) ≤
      (scale1557 d p₀ t q F x * Real.exp h)^2) ∧
    ∀ (i : Move1493Wide d G cap) (l : ℕ), l ≤ G^40 →
    ∀ z : Fin q.p.A × Fin (Count d),
      (∀ σ, 0 ≤ depth1557 d p₀ t q i z F σ + h - Real.log (modulus pr l)) ∧
      (∀ σ, ModO.repConstant (RingOfIntegers.basis E) * (r.p:ℝ)^(max 1 (Fintype.card L)) ≤
        Real.exp (depth1557 d p₀ t q i z F σ + h - Real.log (modulus pr l)))
    := by
  filter_upwards [depth1578Split d sys p₀ pr cap Z C shape current seq,
    column1575Split d sys p₀ pr cap Z C shape current seq K hc,
    eventually_gt_atTop (0:ℕ)] with G hd hp hg r hs t ht j
  intro q W F h
  obtain ⟨hf,hsafe⟩ := hd r
  have he : t.length + 1 = G := by omega
  refine ⟨hf,moment1578Split d p₀ t q F (hp r hs t he j),?_⟩
  intro i l hl z
  exact ⟨fun σ => (hsafe t q i ht l hl σ z).1,fun σ => (hsafe t q i ht l hl σ z).2⟩

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))

theorem raw1582Split (ht : t.length + 1 = G) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d),
    let s := letter1518 d ∘ word1509Wide d p₀ t q x
    let u := picks1509Wide d t j
    ∀ R ∈ (initial r.B s u G).map (Erdos366.Phases.shift r.t),
      ∃ J : Band, physical1576 d R.aut q.p x.1 x.2 R.leaf J ∧
        R.lo = J.lo ∧ R.hi = J.hi := by
  intro q x s u R hR
  have rep : ((initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t)).Perm
      (list1502 G q.p.κ₀ q.p.pos (now d q.p x.2) ++ list1502 G 1 one_pos (q.p.old x.1)) :=
    r.represented t ht.le j x
  rw [ht] at rep
  rcases List.mem_append.mp (rep.mem_iff.mp hR) with hr|hr
  · obtain ⟨⟨l,g,B⟩,hm,rfl⟩ := List.mem_map.mp hr
    exact ⟨B.scale q.p.κ₀ q.p.pos,.inl ⟨B,Finset.mem_toList.mp hm,rfl,rfl⟩,rfl,rfl⟩
  · obtain ⟨⟨l,g,B⟩,hm,rfl⟩ := List.mem_map.mp hr
    refine ⟨B,.inr (Finset.mem_toList.mp hm),?_,?_⟩
    · exact one_mul _
    · exact one_mul _

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {κ : ℝ}

theorem primary1582Split (ht : t.length + 1 = G) (hκ : 0 < κ) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    ∀ (x : Fin q.p.A × Alphabet d) (k : slots1557 G) (m : Fin d.mesh.N)
      (l : L) (g : Gal(E/ℚ)) (J : Band),
      (l,g,J) ∈ now d q.p (col1557 d p₀ t q x k) →
      J.lo ≤ (piece1567 d m).lo → (piece1567 d m).hi ≤ J.hi →
      let D := (piece1567 d m).scale _ (pos1579 d r.B r.t a v hκ k)
      ∃ U : Band, physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q a v x k m l g J mem lo hi D
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  let c := Real.exp (r.t (site1512 r.B (v k) (a k)) + offset1518 d)
  have cp : 0 < c := Real.exp_pos _
  have m0 : (l,g,J) ∈ now1512 d current (word1509Wide d p₀ t q x (a k)) := by
    rw [show a k = position1580 (by omega : 0 < G) k from rfl,letter1580 d p₀ t q ht]
    exact mem
  let R := entry1502 G c cp (l,g,J)
  have m1 : R ∈ (requested1510 r.B (s (a k)) (a k) (u (a k))).map
      (Erdos366.Phases.shift r.t) := by
    have perm := presentAt1512 d r.B (letter1518 d) r.t (v k) current (offset1518 d)
      r.translated (a k) (word1509Wide d p₀ t q x (a k))
    exact perm.mem_iff.mpr (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr m0,rfl⟩)
  have ins := installed1580 r.B s u (a k) (.inl rfl)
  have hr := List.map_subset (Erdos366.Phases.shift r.t) ins m1
  obtain ⟨U,hu,h₁,h₂⟩ := raw1582Split d sys p₀ pr cap Z C shape current r t j ht x R hr
  refine ⟨U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change c * J.lo ≤ c / κ * (piece1567 d m).lo * κ
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left lo cp.le
  · rw [←h₂]
    change c / κ * (piece1567 d m).hi * κ ≤ c * J.hi
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left hi cp.le

theorem extra1582Split (ht : t.length + 1 = G) (hκ : 0 < κ) (hc : 1 ≤ C) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d) (a : extra1577 r.B),
      let D := auxiliary1579 r.B r.t hc r.caps hκ a
      let g := extraAut1577 r.B a
      ∃ (l : L) (U : Band), physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q x a D g
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  have ins := installed1580 r.B s u a.1 (.inr rfl)
  let R := Erdos366.Phases.shift r.t (extraRaw1577 r.B a)
  have hm : R ∈ (initial r.B s u G).map (Erdos366.Phases.shift r.t) :=
    List.mem_map.mpr ⟨_,ins (extraMem1577 r.B a),rfl⟩
  obtain ⟨U,hu,h₁,h₂⟩ := raw1582Split d sys p₀ pr cap Z C shape current r t j ht x R hm
  refine ⟨R.leaf,U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change R.lo ≤ κ⁻¹ * R.lo * κ
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]
  · rw [←h₂]
    change κ⁻¹ * R.hi * κ ≤ R.hi
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
open Erdos366.CoordinateGate
variable {κ : ℝ}

theorem covers1582Split (ht : t.length + 1 = G) (hκ : 0 < κ) (hc : 1 ≤ C)
    (hcur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (M : slots1557 G → Rows d) (y : slots1557 G → Fin (Count d)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    let D := physical1579 d r.B r.t a v hc r.caps hκ
    let o := height1569 (H:=extra1577 r.B) d M y
    ∀ (g : Gal(E/ℚ)) (i), i ∈ tests1569 d M y (extraAut1577 r.B) g →
    ∀ x : Fin q.p.A × Alphabet d,
      (match i with
      | .inl l => active185 d g (middle1567 d l.2) (o g i) (col1557 d p₀ t q x l.1)
      | .inr _ => True) →
      ∃ (w : L → ℕ) (U : L → Band),
        o g i ≤ Erdos366.CoordinateGate.total w r.tree ∧ Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q a v D o g i hi x hx
  let Q := fun l (U : Band) => physical1576 d g q.p x.1 x.2 l U ∧
    Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc U.lo U.hi
  suffices goal : ∃ w : L → ℕ, o g i ≤ ∑ l, w l ∧ (∀ l, w l ≤ 1) ∧
      ∀ l, 0 < w l → ∃ U, Q l U by
    obtain ⟨w,lo,up,bds⟩ := goal
    obtain ⟨U,h₁,h₂,h₃⟩ := setCover1582 w r.tree r.sep r.all Q _ lo up bds
    refine ⟨w,U,h₁,h₂,?_⟩
    intro l hl
    obtain ⟨⟨p,s⟩,e⟩ := h₃ l hl
    exact ⟨p,s,e⟩
  unfold Q
  cases i with
  | inl z =>
    obtain ⟨w,lo,up,m⟩ := active1580 d q.p g z.2 (hcur q.p rfl)
      (col1557 d p₀ t q x z.1) _ hx
    refine ⟨w,lo,up,?_⟩
    intro l hl
    obtain ⟨J,hJ,hlo,hhi⟩ := m l hl
    exact primary1582Split d sys p₀ pr cap Z C shape current r t j ht hκ x z.1 z.2 l g J hJ hlo hhi
  | inr z =>
    have he : extraAut1577 r.B z = g := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).2
    obtain ⟨l,U,hm,hs⟩ := extra1582Split d sys p₀ pr cap Z C shape current r t j ht hκ hc x z
    rw [he] at hm
    refine ⟨fun i => if i = l then 1 else 0,?_,?_,?_⟩
    · change 1 ≤ ∑ i : L, if i = l then (1:ℕ) else 0
      simp
    · intro i
      change (if i = l then (1:ℕ) else 0) ≤ 1
      split <;> omega
    · intro y hy
      by_cases e : y = l
      · subst y
        exact ⟨U,hm,hs⟩
      · simp [e] at hy

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
open WindowPrice Erdos366.TwoCuts
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem coverCost1583Split :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
    ∀ P : (Fin q.p.A × Alphabet d) → Read Z.series (fun _ => (XZ d q.p).env),
    (∀ x, (P x).Realizes (fun i =>
      ((b x.1 x.2).body (Z.series.lab i)).comap (fun u => u x))) →
    ∃ c z : Family (XZ d q.p).Ω,
      (Finset.univ.sup P).Realizes (fun i => z (Z.series.lab i)) ∧
      ((XZ d q.p).background.read Z).Realizes (fun i => c (Z.series.lab i)) ∧
      Covers Z (XZ d q.p).env c z (∑ _ : Fin q.p.A × Alphabet d, phase1503 E r.tree G) := by
  intro q b P hp
  exact generic1583 d Z q.p (fun x => (b x.1 x.2).body) (phase1503 E r.tree G)
    (fun x => pieceCode1505 (b x.1 x.2)) P hp

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))

open WindowPrice Finset Module
open Erdos366.RawPacket Erdos366.SourceCost
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable (l : ℕ) (M : Rows d) (v : FinPlace E) (R : ℝ)

theorem actualSweep1584Split (hg : 0 < G) :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
    let I := cells229 (XZ d q.p) (Fin (Count d))
    ∀ (s u w : Fin q.p.A × Fin (Count d) → ℝ) (o : I ≃ Fin (Fintype.card I)),
    s ≤ u → Antitone (fun k => u (o.symm k).1) →
    (∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ,
      ∃ P : (Fin q.p.A × Alphabet d) → Read Z.series (fun _ => (XZ d q.p).env),
      (∀ x, (P x).Realizes (fun i =>
        ((b x.1 x.2).body (Z.series.lab i)).comap (fun y => y x))) ∧
      ∀ (i : I) (V : Read Z.series (fun _ => (XZ d q.p).env)),
      (∀ x, P x ≤ V) →
      (XZ d q.p).markers.read Z ≤ V →
      (prefixes (XZ d q.p) pr l).read Z ≤ V →
      Read.tap (up (s i.1)) (fun _ => signal (XZ d q.p) i.1.1 i.2 (M i.1.2)) ≤ V →
      (∀ y : I, o y < o i →
        Read.tap (up (u i.1)) (fun _ => signal (XZ d q.p) y.1.1 y.2 (M y.1.2)) ≤ V) →
      (V ⊔ Read.tap (up (u i.1)) (fun _ => signal (XZ d q.p) i.1.1 i.2 (M i.1.2))).cost - V.cost ≤
        Asymptotic.const Z.U (q.p.out.mass * ((u i.1 - s i.1) * (w i.1 + R)))) →
    let f := value228 (XZ d q.p) sys pr l M (debit228 d q.p id sys pr l)
    f u - f s ≤
      linear203 (fun i => (Count d:ℝ) * w i) 0 u -
      linear203 (fun i => (Count d:ℝ) * w i) 0 s +
      ((Count d:ℝ)*R) * (𝔼 z, (u z - s z)) + (Count d:ℝ)*2 := by
  intro q b I s u w o hle ha H f
  let c := fun i : I => q.p.out.mass * ((u i.1 - s i.1) * (w i.1 + R))
  let e := ∑ _ : Fin q.p.A × Alphabet d, phase1503 E r.tree G
  let D := (XZ d q.p).markers + prefixes (XZ d q.p) pr l
  have ht : (XZ d q.p).background + D = prior228 (XZ d q.p) pr l :=
    (add_assoc _ _ _).symm
  have pure : ((XZ d q.p).background + D).Pure := ht.symm ▸ pure229 d q.p id pr l
  have hwalk := allAtOnce1581 (XZ d q.p).background (row229 (XZ d q.p) M)
    (fun i : I => s i.1) (fun i : I => u i.1) o c sys v D pure
    (fun i => hle i.1) ha (e:=e) (by
      intro κ hk Z
      obtain ⟨P,hP,step⟩ := H κ hk Z
      obtain ⟨w₀,B,h₁,h₂,h₃⟩ := coverCost1583Split d sys p₀ pr cap Z₀ C shape current r t j Z P hP
      refine ⟨_,w₀,B,h₁,h₂,h₃,?_⟩
      intro i V hp hd
      unfold D at hd
      rw [Test.read_add,sup_le_iff] at hd
      simp only [rowRead229]
      exact step i V (fun x => (le_sup (f:=P) (mem_univ x)).trans hp) hd.1 hd.2)
  have fee : phase1503 E r.tree G ≤ (batch G:ℝ) * q.p.out.mass * (G:ℝ)^(-2:ℝ) / 4 :=
    Erdos366.TwoCuts.tree_bound finrank_pos r.ready r.dep.le r.centered
      (Erdos366.PacketFamily.coord_card E G)
  rw [ht] at hwalk
  erw [same229 (r:=XZ d q.p) (u:=u), same229 (r:=XZ d q.p) (u:=s)] at hwalk
  have m := hwalk.trans (twice1584 d q.p s u w R fee hg)
  have hn : 0 < normalizer (XZ d q.p) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr q.p.many) (batch_pos G)) q.p.out.mass_pos
  let : Nonempty (Fin (Count d)) := ⟨firstIdx187 d⟩
  have norm := normalized229 (XZ d q.p) s u w R 2
  simp only [Fintype.card_fin] at norm
  unfold f value228
  rw [sub_sub_sub_cancel_right,← sub_div]
  exact (div_le_div_of_nonneg_right m hn.le).trans_eq norm

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
open Erdos366.BatchGate Real Erdos366.UniformStep Erdos366.Phases
open Global366.GainLink.Packet Module

theorem prime1585Split :
    ∃ v : FinPlace E, v.resPrime.val = r.p ∧ Split E v.resPrime.val ∧
      (G:ℝ)^6 ≤ log v.resPrime.val ∧ log v.resPrime.val ≤ (G:ℝ)^6 + 1 + grain G ∧
      Injects G (log v.resPrime.val) r.t ∧ ∀ l, ¬ v.resPrime.val ∣ modulus pr l := by
  obtain ⟨hr,hp,hq,_,sp,⟨v⟩,lo,hi⟩ := r.joint
  refine ⟨v.val,v.property,?_⟩
  rw [v.property]
  have ht := r.pl.2.1.2.2.1
  rw [hr] at ht
  refine ⟨sp,lo,hi,ht,?_⟩
  intro l h
  have hx : r.p ∣ ∏ p ∈ pr, p.val := hp.dvd_of_dvd_pow h
  obtain ⟨q,mem,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hx
  exact hq ⟨q,mem,((Nat.prime_dvd_prime_iff_eq hp q.property).mp hd).symm⟩

theorem grid1585Split :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    ∀ x y, q.p.mix x y = ∏ i, grid1498Wide d t i (q.word x i) (q.word y i) := by
  intro q x y
  rfl

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
open Erdos366.BatchGate Real Erdos366.UniformStep Erdos366.Phases
open Global366.GainLink.Packet Module
open Erdos366.Columns OAI.NumberTheory.Beal.Profile
variable {κ : ℝ} (hκ : 0 < κ) (hc : 1 ≤ C) (ht : t.length+1 = G)

theorem panel1585Split (hκ : 0 < κ) (hc : 1 ≤ C) (ht : t.length+1 = G)
    (hw : 2*span1518 d ≤ (G:ℝ)) (M : slots1557 G → Rows d)
    (y : slots1557 G → Fin (Count d)) :
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    let R := tests1569 d M y (extraAut1577 r.B)
    let U := physical1579 d r.B r.t a v hc r.caps hκ
    let W := baseWidth1514 d pr p₀ G
    let F := W + fillers1575 r.B / (finrank ℚ E:ℝ)
    ((finrank ℚ E:ℝ) * (F-W) = ∑ b, (auxiliary1579 r.B r.t hc r.caps hκ b).len) ∧
    (∀ g, ∀ i ∈ R g, ∀ l ∈ R g, i ≠ l → Disjoint (U i : Set ℝ) (U l : Set ℝ)) ∧
    (∀ g, ∃ A : Set ℝ, IsBand A ∧ SimpleBand (r.p:ℝ) A ∧ ∀ i ∈ R g, (U i : Set ℝ) ⊆ A) := by
  have _used := ht
  intro a v R U W F
  have hpos : 0 < (finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have inj := r.pl.2.1.2.2.1
  rw [r.joint.1] at inj
  refine ⟨?_,separated1579 d r.B r.t M y a v hc r.caps hκ (inject1580 _) hw
    (Nat.cast_pos.mpr r.joint.2.1.pos) inj⟩
  unfold F
  rw [add_sub_cancel_left,mul_div_cancel₀ _ hpos.ne',invariant1579]

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns
open OAI.NumberTheory.Beal.Profile WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Module Finset

theorem actualPrice1587Split (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop,
    ∀ (r : Run1883 d sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide d G cap)) (i : Move1493Wide d G cap),
    ∀ (ht : t.length+1 = G) {v : FinPlace E}, v.resPrime.val = r.p →
    ∀ {κ : ℝ} (Z : ScaledModel v κ) (hκ : 0 < κ),
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t i.j
    sharpRun1883 d sys p₀ pr cap Z₀ C shape current K r →
    ∀ l : ℕ, l ≤ G^40 → ∀ z : Fin q.p.A × Fin (Count d), ∀ b : Fin (batch G),
    ∀ (V : Read Z.series (fun _ => (XZ d q.p).env)) {a u : ℝ},
    0 ≤ a → a ≤ u → u ≤ (G:ℝ)^250 → (prefixes (XZ d q.p) pr l).read Z ≤ V →
    (∀ y, rank1543 d p₀ t q y < rank1543 d p₀ t q z →
      Read.tap (up u) (fun _ => observed1554 d p₀ t q i y b) ≤ V) →
    Read.tap (up a) (fun _ => observed1554 d p₀ t q i z b) ≤ V →
    ∀ {N m s : ℕ}, 1 ≤ N → max 1 (Fintype.card L)+N-1 ≤ m → m < s →
    let T := position1580 (by omega : 0 < G)
    let J := picks1509Wide d t i.j ∘ T
    let A := tests1569 d (matrix1557 d t i) (row1557 d p₀ t q z) (extraAut1577 r.B)
    let D := physical1579 d r.B r.t T J hc r.caps hκ
    let o := height1569 (H:=extra1577 r.B) d (matrix1557 d t i) (row1557 d p₀ t q z)
    (∀ g, ∀ y ∈ A g, (D y).hi * u ≤ Erdos366.Rho.top v.resPrime N m s) →
    (∀ g, ∀ y ∈ A g, ∀ x : Fin q.p.A × Alphabet d,
      (match y with
      | .inl b => active185 d g (middle1567 d b.2) (o g y) (col1557 d p₀ t q x b.1)
      | .inr _ => True) →
      jet1559 (XZ d q.p) Z g (o g y) m s (D y) u ((XZ d q.p).value x.1 b x.2) ≤ V) →
    (V ⊔ Read.tap (up u) (fun _ => observed1554 d p₀ t q i z b)).cost - V.cost ≤
      Asymptotic.const Z.U (q.p.out.mass * ((u-a) *
        ((asFactors1497Wide d p₀ pr t q).width l z.1 + selectedWidth187 d p₀ G i.M z.2 +
          (finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)))) := by
  filter_upwards [prices1578Split d sys p₀ pr cap Z₀ C shape current seq K cur,
    readable1574 d p₀, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*span1518 d))]
    with G price read hw r t i ht v hv κ Z hκ q sharp l hl z b V a u ha hu htall hp hj h₀
      N m s hn hm hs T J A D o top letters
  have hlen : t.length = G-1 := by omega
  obtain ⟨_,hf,dep⟩ := price r sharp t hlen i.j
  obtain ⟨hD,hZ⟩ := dep i l hl z
  have hgrid := grid1585Split d sys p₀ pr cap Z₀ C shape current r t i.j
  obtain ⟨hF,sep,simpB⟩ := panel1585Split d sys p₀ pr cap Z₀ C shape current r t i.j
    ht hκ hc ht hw (matrix1557 d t i) (row1557 d p₀ t q z)
  obtain ⟨_,eq,sp,lo,_,_,unit⟩ := prime1585Split d sys p₀ pr cap Z₀ C shape current r
  rw [eq,← hv] at sp lo unit
  rw [← hv] at hZ simpB
  rw [← mul_assoc]
  refine account1573 d p₀ t q i z
    (baseWidth1514 d pr p₀ G + fillers1575 r.B / (finrank ℚ E:ℝ)) ((G:ℝ)^(1/8:ℝ)) pr l
    _ (pos1579 d r.B r.t T J hκ) (extraAut1577 r.B) (auxiliary1579 r.B r.t hc r.caps hκ)
    hlen hF hgrid Z b V ha hu htall (hf b) hD hZ hp hj h₀ sp hκ hn hm hs (unit l) sep simpB top ?_
  intro g
  refine read Z lo t q i z b hlen hgrid g _ (pos1579 d r.B r.t T J hκ) u N m s
    (extraAut1577 r.B) (auxiliary1579 r.B r.t hc r.caps hκ) hκ hn hm hs (ha.trans hu)
    (top g) V hj ?_
  intro y hy x hx
  exact letters g y hy x (by cases y <;> exact hx)

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns
open OAI.NumberTheory.Beal.Profile WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Module Finset
open Erdos366.RawPacket

theorem coordinate1588Split (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop,
    ∀ (r : Run1883 d sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide d G cap)) (i : Move1493Wide d G cap),
    t.length+1 = G → ∀ {v : FinPlace E}, v.resPrime.val = r.p →
    ∀ {κ : ℝ} (Z : ScaledModel v κ), 0 < κ →
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t i.j
    let body := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t i.j
    sharpRun1883 d sys p₀ pr cap Z₀ C shape current K r →
    ∃ P : (Fin q.p.A × Alphabet d) → Read Z.series (fun _ => (XZ d q.p).env),
    (∀ x, (P x).Realizes (fun k =>
      ((body x.1 x.2).body (Z.series.lab k)).comap (fun y => y x))) ∧
    ∀ l : ℕ, l ≤ G^40 → ∀ z : Fin q.p.A × Fin (Count d), ∀ b : Fin (batch G),
    ∀ (V : Read Z.series (fun _ => (XZ d q.p).env)) {a u : ℝ},
    0 ≤ a → a ≤ u → u ≤ (G:ℝ)^250 → (∀ x, P x ≤ V) →
    (XZ d q.p).markers.read Z ≤ V → (prefixes (XZ d q.p) pr l).read Z ≤ V →
    (∀ y, rank1543 d p₀ t q y < rank1543 d p₀ t q z →
      Read.tap (up u) (fun _ => observed1554 d p₀ t q i y b) ≤ V) →
    Read.tap (up a) (fun _ => observed1554 d p₀ t q i z b) ≤ V →
    (V ⊔ Read.tap (up u) (fun _ => observed1554 d p₀ t q i z b)).cost - V.cost ≤
      Asymptotic.const Z.U (q.p.out.mass * ((u-a) *
        ((asFactors1497Wide d p₀ pr t q).width l z.1 + selectedWidth187 d p₀ G i.M z.2 +
          (finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)))) := by
  filter_upwards [actualPrice1587Split d sys p₀ pr cap Z₀ C shape current seq K hc cur,
      height1588 (depth shape)] with G cost size r t i ht v hv κ Z hκ q body sharp
  obtain ⟨hg,hd,hD⟩ := size
  obtain ⟨P,hP,hmarks⟩ :=
    supply1576Split d sys p₀ pr cap Z₀ C shape current r t i.j Z hg hd hκ
  refine ⟨P,hP,?_⟩
  intro l hl z b V a u ha hu top hV markers hpref earlier old
  let T := position1580 hg
  let J := picks1509Wide d t i.j ∘ T
  let M := matrix1557 d t i
  let y := row1557 d p₀ t q z
  let A := tests1569 d M y (extraAut1577 r.B)
  let D := physical1579 d r.B r.t T J hc r.caps hκ
  let o := height1569 (H:=extra1577 r.B) d M y
  let I := Σ g : Gal(E/ℚ), ↥(A g)
  let active := fun j : I => fun x : Fin q.p.A × Alphabet d =>
    match j.2.val with
    | .inl c => active185 d j.1 (middle1567 d c.2) (o j.1 j.2.val) (col1557 d p₀ t q x c.1)
    | .inr _ => True
  have hh : u ≤ (G:ℝ)^300 / 3^depth r.tree := by rw [r.dep]; exact top.trans hD
  have cov := covers1582Split d sys p₀ pr cap Z₀ C shape current r t i.j ht hκ hc cur M y
  obtain ⟨N,hn,req⟩ := (hmarks (fun j : I => j.1) (fun j => D j.2.val)
    (fun j => o j.1 j.2.val) active u (ha.trans hu) hh
    (fun j x hx => cov j.1 j.2.val j.2.property x (by
      rcases j with ⟨g,⟨c,hc'⟩⟩
      cases c <;> exact hx))).exists
  obtain ⟨m,s,hm,hs,hdigit⟩ := depth1588 v.resPrime N (max 1 (Fintype.card L)) hn
  obtain ⟨energy,pass⟩ := req m s hm hs hdigit
  refine cost r t i ht hv Z hκ sharp l hl z b V ha hu top hpref earlier old hn hm hs ?_ ?_
  · exact fun g j hj => energy ⟨g,j,hj⟩
  · exact fun g j hj x hx => pass V hV markers ⟨g,j,hj⟩ x (by cases j <;> exact hx) b

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns
open OAI.NumberTheory.Beal.Profile WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Module Finset
open Erdos366.RawPacket
open Erdos366.LinearGate

theorem terminalSweep1589Split (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ r : Run1883 d sys p₀ pr cap Z₀ C shape current G,
      sharpRun1883 d sys p₀ pr cap Z₀ C shape current K r →
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G → ∀ k : Fin (G^40),
        let a := schedule1883 d sys p₀ pr cap Z₀ C shape current r t i.j
        let l := k.val + 1
        let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
        let b := (𝔼 z, u z) - radius203 G cap
        let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
        let q := asFactors1497Wide d p₀ pr t a
        let f := value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l)
        let F := linear203 (tariff1493 d a.p p₀ i.M (q.width l)) 0
        b ∈ Set.Icc 0 ((G:ℝ)^250) → (∀ z, u z ∈ Set.Icc ((G:ℝ)^6) ((G:ℝ)^250)) →
        f (u ⊔ lo) - f lo ≤ F (u ⊔ lo) - F lo +
          ((Count d:ℝ)*R1586 E G) * (𝔼 z, ((u ⊔ lo) z - lo z)) + (Count d:ℝ)*2 := by
  filter_upwards [coordinate1588Split d sys p₀ pr cap Z₀ C shape current seq K hc cur,
    eventually_gt_atTop (0:ℕ)] with G step hg r sharp i t ht k a l u b lo q f F hb hu
  obtain ⟨o,rank,anti⟩ := order1543 d p₀ t a i
  obtain ⟨v,hv,_⟩ := prime1585Split d sys p₀ pr cap Z₀ C shape current r
  let w := fun z : Fin a.p.A × Fin (Count d) =>
    q.width l z.1 + selectedWidth187 d p₀ G i.M z.2
  refine actualSweep1584Split d sys p₀ pr cap Z₀ C shape current r t i.j l i.M v (R1586 E G)
    hg lo (u ⊔ lo) w o le_sup_right (fun _ _ h => sup_le_sup (anti h) le_rfl) ?_
  intro κ hk Z
  obtain ⟨P,hP,hstep⟩ := step r t i ht hv Z hk sharp
  refine ⟨P,hP,?_⟩
  intro z V hP' hM hp old earlier
  refine hstep l k.isLt z.1 z.2 V (a:=b) (u:=(u ⊔ lo) z.1) hb.1
    le_sup_right (sup_le (hu z.1).2 hb.2) hP' hM hp ?_ old
  exact fun y hy => earlier (y,z.2) (rank _ _ hy)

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
open scoped BigOperators Asymptotics
set_option maxHeartbeats 14500000
set_option maxRecDepth 25000

variable (Good : ∀ G : ℕ, Run1883 d sys p₀ pr cap Z C shape current G → Prop)

def selection1591Split : Prop :=
    ∃ (N : ℕ) (r : ∀ G : ℕ, N ≤ G → Run1883 d sys p₀ pr cap Z C shape current G)
      (s : ∀ G : ℕ, List (Move1493Wide d G cap)),
      (∀ G (hG : N ≤ G), Good G (r G hG)) ∧
      (∀ G, 0 < G → (s G).length < G) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ hG : N ≤ G,
        let Q := offers1883 d sys p₀ pr cap Z C shape current (r G hG)
        ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
          discrepancy d (XZ d (Q (s G) j).p) sys p₀ pr M h ≤ ε

omit [IsGalois ℚ E] in
theorem signs1591Split (rep : Represents sys Z) (hc : 1 ≤ C)
    (lo hi : ℕ → ℝ) (small : Tendsto (fun G => (hi G-lo G)/(G:ℝ)) atTop (𝓝 0))
    (ends : ∀ᶠ G : ℕ in atTop, ∃ r : Run1883 d sys p₀ pr cap Z C shape current G,
      Good G r ∧
      let Q := offers1883 d sys p₀ pr cap Z C shape current r
      (∀ j, lo G ≤ basal1493 d sys p₀ pr (Q [] j) + error1493 d G) ∧
      (∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi G)) :
    selection1591Split d sys p₀ pr cap Z C shape current Good := by
  obtain ⟨N,good⟩ := eventually_atTop.1 (ends.and
    (stop1531Split d sys p₀ pr cap Z C shape current rep hc))
  have pick (G : ℕ) (h : N ≤ G) :
      ∃ (r : Run1883 d sys p₀ pr cap Z C shape current G)
        (s : List (Move1493Wide d G cap)),
        Good G r ∧
        let Q := offers1883 d sys p₀ pr cap Z C shape current r
        s.length < G ∧ ∀ j (M : Rows d), Function.Bijective M.mulVec →
        boundedEntries M (Real.exp ((G:ℝ)^4)) →
        ∀ t : Fin (Count d) → ℝ, Antitone t → (∀ i, 0 ≤ t i ∧ t i ≤ cap) →
          discrepancy d (XZ d (Q s j).p) sys p₀ pr M t ≤
            (hi G-lo G)/(G:ℝ) + error1493 d G := by
    obtain ⟨⟨r,keep,h₀,h₁⟩,stop⟩ := good G h
    obtain ⟨s,hs⟩ := stop r (lo G) (hi G) h₀ h₁
    exact ⟨r,s,keep,hs⟩
  choose r t ht using pick
  let s := fun G => if h : N ≤ G then t G h else []
  refine ⟨N,r,s,fun G h => (ht G h).1,?_,?_⟩
  · intro G hG
    dsimp only [s]
    split
    · rename_i h; exact (ht G h).2.1
    · exact hG
  intro ε he
  have lim : Tendsto (fun G => (hi G-lo G)/(G:ℝ) + error1493 d G) atTop (𝓝 0) := by
    simpa only [zero_add] using small.add (vanishes1493 d)
  filter_upwards [lim.eventually (gt_mem_nhds he)] with G bound hG
  intro Q j M hm size h ho hr
  simp only [s,dite_eq_left hG]
  exact ((ht G hG).2.2 j M hm size h ho hr).trans bound.le

omit [IsGalois ℚ E] in
theorem lastOnly1591Split (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C)
    (hi : ℕ → ℝ) (small : Tendsto (fun G => hi G/(G:ℝ)) atTop (𝓝 0))
    (last : ∀ᶠ G : ℕ in atTop, ∃ r : Run1883 d sys p₀ pr cap Z C shape current G,
      Good G r ∧
      let Q := offers1883 d sys p₀ pr cap Z C shape current r
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi G) :
    selection1591Split d sys p₀ pr cap Z C shape current Good := by
  refine signs1591Split d sys p₀ pr cap Z C shape current Good rep hc
    (fun _ => -(Count d:ℝ)*(5/4)) hi ?_ ?_
  · simp only [sub_div]
    simpa only [sub_zero] using small.sub
      (tendsto_const_nhds (x := -(Count d:ℝ)*(5/4)) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [last,firstSign1542Split d sys p₀ pr cap Z C shape current hp rep hc,
      eventually_ge_atTop 1] with G h h₀ hg
    obtain ⟨r,keep,hr⟩ := h
    refine ⟨r,keep,fun j => ?_,hr⟩
    apply le_trans _ (h₀ r j)
    exact mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) < 4)
        (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hg : 1 ≤ (G:ℝ))))
      (neg_nonpos.mpr (Nat.cast_nonneg _))

omit [IsGalois ℚ E] in
theorem sweepOnly1591Split (hp : splitSequence E pr p₀) (rep : Represents sys Z)
    (hc : 1 ≤ C) (hcap : 0 < cap)
    (scale : Tendsto (fun G => baseWidth1514 d pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (last : ∀ᶠ G : ℕ in atTop, ∃ r : Run1883 d sys p₀ pr cap Z C shape current G,
      Good G r ∧
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G → ∀ k : Fin (G^40),
        let a := schedule1883 d sys p₀ pr cap Z C shape current r t i.j
        let l := k.val + 1
        let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
        let b := (𝔼 z, u z) - radius203 G cap
        let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
        let q := asFactors1497Wide d p₀ pr t a
        let f := value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l)
        let F := linear203 (tariff1493 d a.p p₀ i.M (q.width l)) 0
        b ∈ Set.Icc 0 ((G:ℝ)^250) → (∀ z, u z ∈ Set.Icc ((G:ℝ)^6) ((G:ℝ)^250)) →
        f (u ⊔ lo) - f lo ≤ F (u ⊔ lo) - F lo +
          ((Count d:ℝ)*R1586 E G) * (𝔼 z, ((u ⊔ lo) z - lo z)) + (Count d:ℝ)*2) :
    selection1591Split d sys p₀ pr cap Z C shape current Good := by
  obtain ⟨hn,hr⟩ := bounds1586 E
  let W := fun g : ℕ => tariffCap1544 d * (g:ℝ)^100
  let hi := fun g : ℕ => budget203 g cap (W g) ((Count d:ℝ)*R1586 E g) ((Count d:ℝ)*2)
  have ec : Tendsto (fun g : ℕ => (Count d:ℝ)*2/(g:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have bound : Tendsto (fun g : ℕ => hi g/(g:ℝ)) atTop (𝓝 0) :=
    rate203 (H:=cap) (e:=fun _ => (Count d:ℝ)*2)
      (R:=fun g => (Count d:ℝ)*R1586 E g) (W:=W) ec (hr.const_mul_left _)
      ((Asymptotics.isBigO_refl (fun g : ℕ => (g:ℝ)^100) atTop).const_mul_left _)
  refine lastOnly1591Split d sys p₀ pr cap Z C shape current Good hp rep hc hi bound ?_
  obtain ⟨hw,tari⟩ := tariff1544 d p₀ pr scale
  filter_upwards [last,tari,depth1545 d p₀ hcap,eventually_gt_atTop 0,
    terminalPackets1553Split d sys p₀ pr cap Z C shape current]
    with G good tar depthBound hg estimate
  obtain ⟨r,keep,joint⟩ := good
  refine ⟨r,keep,?_⟩
  intro Q i t ht
  let a := schedule1883 d sys p₀ pr cap Z C shape current r t i.j
  apply terminal1543 d sys p₀ pr t a i hg hcap (W:=W G) (R:=R1586 E G) (e:=2)
    (mul_nonneg hw (by positivity)) (hn G)
  intro k
  have hb := depthBound t a i
  have hlen : t.length < G := by simp [← ht]
  exact ⟨tar t a i (k.val+1), fun j c => estimate r t hlen i.j j c (k.val+1) _ hb.1,
    joint i t ht k hb.1 hb.2⟩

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
omit [IsGalois ℚ E]

theorem family1597Split (Good : ∀ G, Run1883 d sys p₀ pr cap Z C shape current G → Prop)
    (sel : selection1591Split d sys p₀ pr cap Z C shape current Good) :
    ∃ q : ∀ G : ℕ, Fin (G^2) → Plan d G,
      candidateUpper1529 d sys p₀ pr cap (fun G j => XZ d (q G j)) ∧
      ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 d sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide d G cap)), Good G r ∧ t.length < G ∧
        ∀ j, q G j = (schedule1883 d sys p₀ pr cap Z C shape current r t j).p := by
  obtain ⟨N,r,s,keep,len,upper⟩ := sel
  let base := (schedule1883 d sys p₀ pr cap Z C shape current (r (N+1) (by omega))
    (s (N+1)) ⟨0,by positivity⟩).p
  let q := fun (G : ℕ) (j : Fin (G^2)) => if hg : N ≤ G then
    (schedule1883 d sys p₀ pr cap Z C shape current (r G hg) (s G) j).p else blank187 d base
  refine ⟨q,?_,?_⟩
  · intro ε he
    filter_upwards [upper ε he,eventually_ge_atTop N] with G h hg j
    simp only [q,dite_eq_left hg]
    exact h hg j
  · filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with G hg pos
    refine ⟨r G hg,s G,keep G hg,len G pos,?_⟩
    intro j
    simp only [q,dite_eq_left hg]

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stop1531Split
#print axioms Erdos366.Skeleton.Neutral.exposure1575Split
#print axioms Erdos366.Skeleton.Neutral.terminal1575Split
#print axioms Erdos366.Skeleton.Neutral.column1575Split
#print axioms Erdos366.Skeleton.Neutral.supply1576Split
#print axioms Erdos366.Skeleton.Neutral.moment1578Split
#print axioms Erdos366.Skeleton.Neutral.depth1578Split
#print axioms Erdos366.Skeleton.Neutral.prices1578Split
#print axioms Erdos366.Skeleton.Neutral.raw1582Split
#print axioms Erdos366.Skeleton.Neutral.primary1582Split
#print axioms Erdos366.Skeleton.Neutral.extra1582Split
#print axioms Erdos366.Skeleton.Neutral.covers1582Split
#print axioms Erdos366.Skeleton.Neutral.coverCost1583Split
#print axioms Erdos366.Skeleton.Neutral.actualSweep1584Split
#print axioms Erdos366.Skeleton.Neutral.prime1585Split
#print axioms Erdos366.Skeleton.Neutral.grid1585Split
#print axioms Erdos366.Skeleton.Neutral.panel1585Split
#print axioms Erdos366.Skeleton.Neutral.actualPrice1587Split
#print axioms Erdos366.Skeleton.Neutral.coordinate1588Split
#print axioms Erdos366.Skeleton.Neutral.terminalSweep1589Split
#print axioms Erdos366.Skeleton.Neutral.selection1591Split
#print axioms Erdos366.Skeleton.Neutral.signs1591Split
#print axioms Erdos366.Skeleton.Neutral.lastOnly1591Split
#print axioms Erdos366.Skeleton.Neutral.sweepOnly1591Split
#print axioms Erdos366.Skeleton.Neutral.family1597Split
