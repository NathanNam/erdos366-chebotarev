import SK1890End
import SK1882End
import SK1783End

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
open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1150000
set_option maxRecDepth 17000

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem frame1737Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1883 D₀ sys p₀ pr cap Z₀ C shape current G)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j₀ : Fin (G^2))
    (ρ : U₀ ≃ Fin (Fintype.card U₀)) :
    let q := schedule1883 D₀ sys p₀ pr cap Z₀ C shape current r t j₀
    let u := restrictTo D₀ q.p (reduced1633 d Y₀)
    let k := key1656 D₀ p₀ t q
    ∃ o : cells229 u U₀ ≃ Fin (Fintype.card (cells229 u U₀)),
      (∀ H b : ℝ, Antitone (fun z => u.floor (o.symm z).1.1 + (H/2+b))) ∧
      ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
        (H b : ℝ) (i : cells229 u U₀) (R : Read Z.series (fun _ => u.env)),
      (row229 u (ident1615 E U₀) i).read Z (u.floor i.1.1 + H/2) ≤ R →
      (∀ j, o j < o i →
        (row229 u (ident1615 E U₀) j).read Z (u.floor i.1.1 + (H/2+b)) ≤ R) →
      Read.tap (up (u.floor i.1.1 + H/2))
        (fun _ => signal u i.1.1 i.2 (ident1615 E U₀ i.1.2)) ≤ R ∧
      (∀ y : Fin q.p.A × U₀, (k y.1,ρ y.2) < (k i.1.1,ρ i.1.2) →
        Read.tap (up (u.floor i.1.1 + H/2 + b))
          (fun _ => signal u y.1 i.2 (ident1615 E U₀ y.2)) ≤ R) ∧
      (∀ c, ρ c < ρ i.1.2 →
        Read.tap (up (u.floor i.1.1 + H/2 + b))
          (fun _ => signal u i.1.1 i.2 (ident1615 E U₀ c)) ≤ R) ∧
      (row229 u (ident1615 E U₀) i).read Z (u.floor i.1.1 + (H/2+b)) =
        Read.tap (up (u.floor i.1.1 + H/2 + b))
          (fun _ => signal u i.1.1 i.2 (ident1615 E U₀ i.1.2)) := by
  intro q u k
  obtain ⟨o,hc,_,h⟩ := commonOrder1656Split d sys p₀ pr cap Z₀ C shape current r t ht j₀ ρ
  refine ⟨o, ?_, ?_⟩
  · intro H b
    simpa only [add_assoc] using (h j₀).2.2 H b
  · intro v κ Z H b i R mid prev
    exact cell1737 u ρ k o (h j₀).2.1 hc Z H b i R mid prev

end

section
open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Erdos366.QuotientTerm Erdos366.SingleRuns Erdos366.Paths
open Finset
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem budget1738Split (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (H : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ G : ℕ in atTop, ∀ (sys : WindowPrice.System E)
      (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
      (current : ↥(D₀).positiveMass → Labels E L)
      (r : Run1883 D₀ sys p₀ pr H Z₀ C shape current G)
      (t : List (Move1493Wide D₀ G H)) (j₀ : Fin (G^2)) (l : ℕ)
      (M : Fin (G^2) → Rows d) (q : Fin (G^2) → Fin (Count d) → ℕ)
      (h : Fin (Count d) → ℝ)
      (f : Fin (G^2) → Gal(E/ℚ) → Fin d.mesh.N → Fin (Fintype.card L) → U₀ → ℝ)
      (w : ∀ j i, PPlace E (q j i) → U₀ → ℝ)
      (W : (Fin (G^2) × Fin d.mesh.N) → Band)
      (hq : Function.Injective (fun u : Fin (G^2) × Fin (Count d) => q u.1 u.2)),
      (∀ j g m a, (∑ z, f j g m a z) =
        (∑ i ∈ pivots (jetSubspace d (M j) 1 g (middle1567 d m) (a.val+1)), (H-h i))/2) →
      (∀ j, (∑ z, ∑ i, ∑ v : PPlace E (q j i),
        w j i v z / (G:ℝ)^2 * Real.log (Nat.card (rf186 v.val))) =
        (∑ i, (H-h i) * (Module.finrank ℚ E : ℝ) * Real.log (q j i))/2/(G:ℝ)^2) →
      (∀ j m, (W (j,m)).len = (piece1567 d m).len) →
    ∃ s : residueSlots1672 E (aux1680 q) → U₀ → ℝ,
      (∀ j i v, s (reindex1686 q E hq ⟨j,i,v⟩) = w j i v) ∧
      let a := schedule1883 D₀ sys p₀ pr H Z₀ C shape current r t j₀
      let v := restrictTo D₀ a.p (reduced1633 d Y₀)
      let e := ∑ _ : Fin a.p.A × U₀, phase1503 E r.tree G
      let ε := ∑ _ : Fin a.p.A × F₀, phase1503 E r.tree G
      let b := H/(2*(G:ℝ)^2)
      let z := (Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)
      let savings := fun c : U₀ =>
        (∑ g, ∑ y : Fin (G^2) × Fin d.mesh.N, ∑ i, (W y).len *
          pad1693 (fun k => f y.1 g y.2 k c / (G:ℝ)^2) i) +
        ∑ x, s x c / (G:ℝ)^2 * Real.log (Nat.card (rf186 x.2.val))
      let u := fun i : cells229 v U₀ =>
        a.p.out.mass*(b * ((asFactors1497Wide D₀ p₀ pr t a).width l i.1.1 +
          (Module.finrank ℚ E:ℝ) * Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
            (reduced1633 d Y₀ i.1.2)) + z) - savings i.1.2)
      ((∑ i, u i)+(e+e)+ε)/normalizer v ≤
        b * shiftSlope187 v pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) -
          ((∑ j, delta1614 d (M j) (q j) H h)/(G:ℝ)^2 - η)/2 := by
  filter_upwards [budget1718 d p₀ pr H hη] with G bill sys Z₀ C shape current r t j₀ l M q h f w W hq hf hr hW
  obtain ⟨s, hs, total⟩ := aggregate1701 d M q H h f w ((G:ℝ)^2) W hq hf hr hW
  refine ⟨s, hs, ?_⟩
  intro a v e ε b z savings u
  exact bill l (asFactors1497Wide D₀ p₀ pr t a) e ε (∑ j, delta1614 d (M j) (q j) H h)
    savings total (phase1655Split D₀ sys p₀ pr H Z₀ C shape current r t j₀ (reduced1633 d Y₀))
    (phase1655Split D₀ sys p₀ pr H Z₀ C shape current r t j₀ (spare1595 d Y₀))

end

section
open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 720000
set_option maxRecDepth 15500

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

open Erdos366.QuotientTerm Erdos366.SingleRuns Erdos366.Paths
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 6700000
set_option maxRecDepth 34000
local notation "F₀" => Alphabet d ⊕ Y₀

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥(blank1593 d (Extra (Padded d))).positiveMass → Labels E L)

open Erdos366.BatchGate Erdos366.RingGate Erdos366.Skeleton.BasisUse Finset
open Erdos366.RegisterGate Erdos366.Phases WindowPrice
local notation "N" => Count d
local notation "L₀" => Fin (Fintype.card L)

theorem contrast1743Split (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (hcap : 0 < cap) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 D₀ sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide D₀ G cap)),
    sharpRun1883 D₀ sys p₀ pr cap Z₀ C shape current K r →
    t.length < G → ∀ (j₀ : Fin (G^2)) {v : FinPlace E}, v.resPrime.val = r.p →
    ∀ (M : Fin (G^2) → Rows d) (q : Fin (G^2) → Fin N → ℕ)
      (R : Fin (G^2) → Matrix (Fin N) (Fin N) (𝓞 E))
      (U : Fin (G^2) → Matrix (Fin N) Y₀ (𝓞 E))
      (T : Fin (G^2) → Matrix (Fin N ⊕ Y₀) F₀ (𝓞 E))
      (h : Fin N → ℝ) (bound err : ℝ),
    (∀ j, Function.Injective (M j).mulVec) →
    (∀ j, admissiblePrimes E G (q j)) →
    Function.Injective (fun z : Fin (G^2) × Fin N => q z.1 z.2) →
    (∀ j, retained1594 G (scaledMass d) (reserveDepth d p₀ G) bound err
      (M j) (q j) (R j) (U j) (T j)) →
    StrictAnti h → (∀ i, 0 < h i ∧ h i < cap) →
    (∀ j (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : L₀),
      oneLayer d v.resPrime.val (M j) (R j) (U j) g (middle1567 d m) (a.val+1) cap h) →
    ∀ l : ℕ, l ≤ G^40 → ∀ {κ : ℝ}, 0 < κ → ∀ Z : ScaledModel v κ,
    (∑ j, delta1614 d (M j) (q j) cap h) - (G:ℝ)^2*η ≤
      ∑ j, contrast1649 d p₀ pr (fun i => (schedule1883 D₀ sys p₀ pr cap Z₀ C shape current r t i).p)
        j₀ M T cap h Z.testPrice l j := by
  filter_upwards [height1588 (depth shape), floor1718 D₀ hcap p₀,
    framePrice1700Split D₀ sys p₀ pr cap Z₀ C shape current seq K hc cur (Count d),
    budget1738Split d p₀ pr cap hη] with G size floors prices budget
  intro r t sharp ht j₀ v hv M q R U T h bound err hm hq inj cert ha hh layer l hl κ hκ Z
  let a := schedule1883 D₀ sys p₀ pr cap Z₀ C shape current r t
  let V := restrictTo D₀ (a j₀).p (reduced1633 d Y₀)
  let W := newer1694 D₀ r.B r.t ⟨t.length,ht⟩ κ hκ
  let ord := Fintype.equivFin U₀
  let b := cap/(2*(G:ℝ)^2)
  let mid := fun i => (a j₀).p.floor i + cap/2
  have hmid (i : Fin (a j₀).p.A) : 0 ≤ mid i ∧ mid i+b ≤ (G:ℝ)^250 := by
    obtain ⟨lo,hi,step⟩ := floors t (a j₀) i
    exact ⟨add_nonneg lo (div_nonneg hcap.le (by norm_num)),step.trans hi⟩
  obtain ⟨P₁,real₁,later⟩ := prices r sharp t j₀ ht hv Z hκ (reduced1633 d Y₀)
  obtain ⟨c₁,a₁,hP,hV,cv⟩ := coverCost1655Split D₀ sys p₀ pr cap Z₀ C shape current r t j₀
    (reduced1633 d Y₀) Z P₁ real₁
  have bg := current1719Split d sys p₀ pr cap Z₀ C shape current r t Z ht size.2.1 hκ cur size.2.2
  obtain ⟨n₀,⟨hn,live⟩,full⟩ :=
    ((later mid b (by unfold b; positivity) hmid).and bg).exists
  obtain ⟨r',s,hr,hs,hnp⟩ := depth1588 v.resPrime n₀ (max 1 (Fintype.card L)) hn
  have step := (live r' s hr hs hnp).2 q hq l hl ord
  have he := common1642Split d sys p₀ pr cap Z₀ C shape current r t ht j₀
  let ε := ∑ _ : Fin (a j₀).p.A × F₀, phase1503 E r.tree G
  have build := fun j => priced1741 d Z pr l (a j).p ord (fun m => W (j,m)) (hm j)
    (hq j) (cert j) ha hh (layer j) hcap.le hκ hn hr hs (floors t (a j))
    ((full j).2 r' s hr hs hnp).1 V (he j) ε ((full j).2 r' s hr hs hnp).2
  choose f w S₁ bf bw sf sw pay reg recov using build
  obtain ⟨z,hz,total⟩ := budget sys Z₀ C shape current r t j₀ l M q h f w W inj sf sw
    (length1742 d r.B r.t ⟨t.length,ht⟩ κ hκ)
  obtain ⟨o,anti,move⟩ := frame1737Split d sys p₀ pr cap Z₀ C shape current r t ht j₀ ord
  let savings := fun c : U₀ =>
    (∑ g, ∑ y : Fin (G^2) × Fin d.mesh.N, ∑ i, (W y).len *
      pad1693 (fun k => f y.1 g y.2 k c / (G:ℝ)^2) i) +
      ∑ x, z x c / (G:ℝ)^2 * Real.log (Nat.card (rf186 x.2.val))
  let bill := fun i : cells229 V U₀ => (a j₀).p.out.mass * (b *
    ((asFactors1497Wide D₀ p₀ pr t (a j₀)).width l i.1.1 +
      (Module.finrank ℚ E:ℝ) * Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
        (reduced1633 d Y₀ i.1.2)) + (Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7))
        - savings i.1.2)
  refine frame1739 d ε p₀ pr (fun i => (a i).p) j₀ M T cap h q l Z hcap.le he S₁ pay reg
    _ hP hV cv η o bill (anti cap b) ?_ total
  intro i Y h₁ h₂ h₃ h₄ hm₁ hp₁
  obtain ⟨tap,prev,earlier,eq⟩ := move Z cap b i Y hm₁ hp₁
  obtain ⟨fj,fq,res,jet⟩ := collected1736 Z V cap ord r' s q W f w z S₁ hκ hcap.le inj hz
    bf bw recov Y h₂ i.1.1 i.2 i.1.2 (hmid i.1.1).1 tap earlier
  rw [eq]
  exact step i.1 i.2 Y
    (fun g u => pad1693 (fun k => f u.1 g u.2 k i.1.2 / (G:ℝ)^2))
    (fun x => z x i.1.2 / (G:ℝ)^2)
    (fun y => (Finset.le_sup (f:=P₁) (mem_univ y)).trans h₁) h₃ h₄ prev tap fj fq res jet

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

open Erdos366.Skeleton.Prime

theorem loss1744Split (primes : SplitIntervals1876) (hi : Imaginary E) (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (f : ∀ G : ℕ, Fin (G^2) → Plan D₀ G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide D₀ G cap)), sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, f G j = (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p)
    (upper : candidateUpper1529 D₀ sys p₀ pr cap (fun G j => XZ D₀ (f G j))) :
    candidateLoss d sys p₀ pr cap (fun G j => XZ d (retain1595 d Y₀ (f G j))) := by
  obtain ⟨bound,err,_,_,comp⟩ :=
    comparison1650Split d sys p₀ pr cap Z C shape current hp hc rep hC K f live upper
  intro h ha hh ε he
  filter_upwards [eventually_gt_atTop (0:ℕ), live,
    primes1882 pr p₀ (Count d) primes hi hp, comp h ha hh ε he,
    contrast1743Split d sys p₀ pr cap Z C shape current hp K hC cur hc (ε/2)
      (div_pos he (by norm_num))] with G hG run pq transfer lower
  obtain ⟨r,t,sharp,ht,eq⟩ := run
  obtain ⟨q,hq,inj⟩ := pq
  obtain ⟨v,hv,sp,lo,_⟩ := prime1585Split D₀ sys p₀ pr cap Z C shape current r
  let j₀ : Fin (G^2) := ⟨0,by positivity⟩
  intro M hm
  obtain ⟨R,U,T,data,finish⟩ := transfer M hm q hq
  have hlog : (G:ℝ)^6/2 ≤ log v.resPrime.val :=
    (half_le_self (by positivity : 0 ≤ (G:ℝ)^6)).trans lo
  have layer := fun j => layers1723 d
    ((data j).2.2.2 v.resPrime.val v.resPrime.property sp hlog)
  have key := lower r t sharp ht j₀ hv M q R U T h bound (err G) (fun j => (hm j).1.1)
    hq inj (fun j => (data j).1) ha hh layer
  refine finish j₀ v ?_
  intro l _ hl
  rw [funext eq]
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact key l hl hκ

end

section
open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 685000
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

theorem select1766Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (K : ℝ)
    (hi : Imaginary E) (primes : SplitIntervals1876)
    (seq : splitSequence E pr p₀) (rep : Represents sys Z) (hC : 1 ≤ C)
    (hp : 0 < cap) (scale : Tendsto (fun G => baseWidth1514 D₀ pr p₀ G / (G:ℝ)^100) atTop (𝓝 1))
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (Good : ∀ G, Run1883 D₀ sys p₀ pr cap Z C shape current G → Prop)
    (all : ∀ᶠ G : ℕ in atTop, ∃ r : Run1883 D₀ sys p₀ pr cap Z C shape current G,
      sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧ Good G r) :
    ∃ q : ∀ G : ℕ, Plan d G,
      costClause d sys p₀ pr cap (fun G => XZ d (q G)) ∧ (∀ G, separates d (q G)) ∧
      ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D₀ sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
        sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧ Good G r ∧ t.length < G ∧
        q G = separated1598 d (retain1595 d Y₀
          (schedule1883 D₀ sys p₀ pr cap Z C shape current r t j).p) := by
  let U := fun G (r : Run1883 D₀ sys p₀ pr cap Z C shape current G) => sharpRun1883 D₀ sys p₀ pr cap Z C shape current K r ∧ Good G r
  have sel : selection1591Split D₀ sys p₀ pr cap Z C shape current U := by
    refine sweepOnly1591Split D₀ sys p₀ pr cap Z C shape current U seq rep hC hp scale ?_
    filter_upwards [all, terminalSweep1589Split D₀ sys p₀ pr cap Z C shape current seq K hC cur]
      with G run cost
    obtain ⟨r,hr⟩ := run
    exact ⟨r,hr,cost r hr.1⟩
  obtain ⟨f,upper,live⟩ := family1597Split D₀ sys p₀ pr cap Z C shape current U sel
  obtain ⟨_,ret⟩ := upper1597 d sys p₀ pr cap Y₀ f hp upper
  have neg := loss1744Split d primes hi sys p₀ pr cap Z C shape current cur seq hp rep hC K f
    (by
      filter_upwards [live] with G off
      obtain ⟨r,t,sharp,ht,eq⟩ := off
      exact ⟨r,t,sharp.1,ht,eq⟩) upper
  obtain ⟨q,cost,split,chosen⟩ := select1601 d Y₀ sys p₀ pr cap f hp ret neg
  refine ⟨q,cost,split,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), live] with G hG offer
  obtain ⟨r,t,sharp,ht,exactPlan⟩ := offer
  obtain ⟨j,hj⟩ := chosen G hG
  exact ⟨r,t,j,sharp.1,sharp.2,ht,by rw [hj,exactPlan j]⟩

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

variable (pr : Finset Nat.Primes) (cap : ℝ)

local notation "Y₀" => Extra (Padded d)

theorem witness1783Split (hi : Imaginary E) (primes : SplitIntervals1876)
    (hp : 0 < cap) :
    let D := blank1593 d Y₀
    ∃ sys : WindowPrice.System E, frame1492 sys ∧
    ∃ (K : ℝ) (p₀ : ℕ → ℕ) (Z : ScaledModel sys.v₀ 0) (C : ℝ)
      (shape : Tree L Unit) (current : ↥D.positiveMass → Labels E L),
      Erdos366.ShadowField.Control E K ∧ splitSequence E pr p₀ ∧ Represents sys Z ∧ 1 ≤ C ∧
      Tendsto (fun G => baseWidth1514 D pr p₀ G / (G:ℝ)^100) atTop (𝓝 1) ∧
      (∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A)) ∧
      Erdos366.SameGate.Separate shape ∧ (∀ l, occurs l shape) ∧
      Erdos366.SameGate.level shape = d.depth ∧
      (∀ {m : ℕ} (p : Plan D m), p.current = current → currentBands D p) ∧
      ∃ q : ∀ G : ℕ, Plan d G,
      costClause d sys p₀ pr cap (fun G => XZ d (q G)) ∧
      (∀ G, separates d (q G)) ∧
      ∀ᶠ G : ℕ in atTop, ∃ (r : Run1883 D sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D G cap)) (j : Fin (G^2)),
        sharpRun1883 D sys p₀ pr cap Z C shape current K r ∧
        uniformRun1883 D sys p₀ pr cap Z C shape current r ∧
        layoutRun1883 D sys p₀ pr cap Z C shape current r ∧ t.length < G ∧
        q G = separated1598 d (retain1595 d Y₀
          (schedule1883 D sys p₀ pr cap Z C shape current r t j).p) := by
  intro D
  obtain ⟨sys,hf,_⟩ := supply1492 E
  obtain ⟨K,ck⟩ := Erdos366.ShadowField.control E
  obtain ⟨p₀,Z,C,shape,current,seq,rep,hC,scale,drift,sep,occ,level,cur,all⟩ :=
    runs1883 D sys pr cap ck hi hf primes hp
  obtain ⟨q,cost,split,live⟩ :=
    select1766Split d sys p₀ pr cap Z C shape current K hi primes seq rep hC hp scale cur
      (fun _ r => uniformRun1883 D sys p₀ pr cap Z C shape current r ∧
        layoutRun1883 D sys p₀ pr cap Z C shape current r) all
  refine ⟨sys,hf,K,p₀,Z,C,shape,current,ck,seq,rep,hC,scale,drift,sep,occ,level,cur,q,
    cost,split,?_⟩
  filter_upwards [live] with G h
  obtain ⟨r,t,j,hs,⟨hu,hl⟩,ht,eq⟩ := h
  exact ⟨r,t,j,hs,hu,hl,ht,eq⟩

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.frame1737Split
#print axioms Erdos366.Skeleton.Neutral.budget1738Split
#print axioms Erdos366.Skeleton.Neutral.contrast1743Split
#print axioms Erdos366.Skeleton.Neutral.loss1744Split
#print axioms Erdos366.Skeleton.Neutral.select1766Split
#print axioms Erdos366.Skeleton.Neutral.witness1783Split
