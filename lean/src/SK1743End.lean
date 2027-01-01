import SK1741End
import SK1742End
import SK1739End
import SK1738End
import SK1737End
import SK1736End
import SK1719End
import SK1700End
import SK1642Common
import SK1588Height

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

theorem contrast1743 (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan D₀ m), p.current = current → currentBands D₀ p)
    (hcap : 0 < cap) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 D₀ sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide D₀ G cap)),
    sharpRun1552 D₀ sys p₀ pr cap Z₀ C shape current K r →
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
      ∑ j, contrast1649 d p₀ pr (fun i => (schedule1530 D₀ sys p₀ pr cap Z₀ C shape current r t i).p)
        j₀ M T cap h Z.testPrice l j := by
  filter_upwards [height1588 (depth shape), floor1718 D₀ hcap p₀,
    framePrice1700 D₀ sys p₀ pr cap Z₀ C shape current seq K hc cur (Count d),
    budget1738 d p₀ pr cap hη] with G size floors prices budget
  intro r t sharp ht j₀ v hv M q R U T h bound err hm hq inj cert ha hh layer l hl κ hκ Z
  let a := schedule1530 D₀ sys p₀ pr cap Z₀ C shape current r t
  let V := restrictTo D₀ (a j₀).p (reduced1633 d Y₀)
  let W := newer1694 D₀ r.B r.t ⟨t.length,ht⟩ κ hκ
  let ord := Fintype.equivFin U₀
  let b := cap/(2*(G:ℝ)^2)
  let mid := fun i => (a j₀).p.floor i + cap/2
  have hmid (i : Fin (a j₀).p.A) : 0 ≤ mid i ∧ mid i+b ≤ (G:ℝ)^250 := by
    obtain ⟨lo,hi,step⟩ := floors t (a j₀) i
    exact ⟨add_nonneg lo (div_nonneg hcap.le (by norm_num)),step.trans hi⟩
  obtain ⟨P₁,real₁,later⟩ := prices r sharp t j₀ ht hv Z hκ (reduced1633 d Y₀)
  obtain ⟨c₁,a₁,hP,hV,cv⟩ := coverCost1655 D₀ sys p₀ pr cap Z₀ C shape current r t j₀
    (reduced1633 d Y₀) Z P₁ real₁
  have bg := current1719 d sys p₀ pr cap Z₀ C shape current r t Z ht size.2.1 hκ cur size.2.2
  obtain ⟨n₀,⟨hn,live⟩,full⟩ :=
    ((later mid b (by unfold b; positivity) hmid).and bg).exists
  obtain ⟨r',s,hr,hs,hnp⟩ := depth1588 v.resPrime n₀ (max 1 (Fintype.card L)) hn
  have step := (live r' s hr hs hnp).2 q hq l hl ord
  have he := common1642 d sys p₀ pr cap Z₀ C shape current r t ht j₀
  let ε := ∑ _ : Fin (a j₀).p.A × F₀, phase1503 E r.tree G
  have build := fun j => priced1741 d Z pr l (a j).p ord (fun m => W (j,m)) (hm j)
    (hq j) (cert j) ha hh (layer j) hcap.le hκ hn hr hs (floors t (a j))
    ((full j).2 r' s hr hs hnp).1 V (he j) ε ((full j).2 r' s hr hs hnp).2
  choose f w S₁ bf bw sf sw pay reg recov using build
  obtain ⟨z,hz,total⟩ := budget sys Z₀ C shape current r t j₀ l M q h f w W inj sf sw
    (length1742 d r.B r.t ⟨t.length,ht⟩ κ hκ)
  obtain ⟨o,anti,move⟩ := frame1737 d sys p₀ pr cap Z₀ C shape current r t ht j₀ ord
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
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contrast1743
