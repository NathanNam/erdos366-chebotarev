import SK1685End
import SK1684End
import SK1679End
import SK1680End
import SK1689Fill
import SK1585End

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


open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366.GainLink.Packet WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.QuotientTerm Erdos366.Paths

theorem liveAccount1691 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)
    (seq : splitSequence E pr p₀) (K : ℝ)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) (J n₀ : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r₀ : Run1530 d sys p₀ pr cap Z₀ C shape current G),
    sharpRun1552 d sys p₀ pr cap Z₀ C shape current K r₀ →
    ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ (j₀ : Fin (G^2)),
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r₀ t j₀
    let h := (G:ℝ)^(1/8:ℝ)
    ∀ (p : Fin (G^2) → Fin n₀ → ℕ), (∀ i, admissiblePrimes E G (p i)) →
    let Q := aux1680 p
    ∀ {v : FinPlace E}, v.resPrime.val = r₀.p →
    ∀ {κ : ℝ} (Z : ScaledModel v κ), 0 < κ → ∀ l : ℕ, l ≤ G^40 →
    ∀ {I : Type} [Fintype I] (ι : I → Alphabet d) (ρ : I ≃ Fin (Fintype.card I))
      (b : Fin (batch G)) (z : Fin q.p.A × I)
      {β : Type} {N r s : ℕ}
      (A : Gal(E/ℚ) → Finset β) (B : Gal(E/ℚ) → β → Band) (o : Gal(E/ℚ) → β → ℕ)
      (T : Gal(E/ℚ) → β → ℝ) (m : residueSlots1672 E Q → ℝ)
      (R : Read Z.series (fun _ => (restrictTo d q.p ι).env))
      {a u : ℝ}, 0 ≤ a → a ≤ u → u ≤ (G:ℝ)^250 →
    ∀
    (_hp : (prefixes (restrictTo d q.p ι) pr l).read Z ≤ R)
    (_hj : ∀ j : Fin q.p.A × I, (key1656 d p₀ t q j.1,ρ j.2) < (key1656 d p₀ t q z.1,ρ z.2) →
      Read.tap (up u) (fun _ => signal (restrictTo d q.p ι) j.1 b (ident1615 E I j.2)) ≤ R)
    (_h₀ : Read.tap (up a) (fun _ => signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2)) ≤ R)
    (_hj₁ : 1 ≤ J)
    (_hn : 1 ≤ N) (_hr : J+N-1 ≤ r) (_hs₁ : r < s)
    (_ho : ∀ g, ∀ i ∈ A g, o g i ∈ Set.Icc 1 J)
    (_ht : ∀ g, ∀ i ∈ A g, T g i ∈ Set.Icc a u)
    (_hm : ∀ x, m x ∈ Set.Icc a u)
    (_hy : ∀ x, Read.tap (up (m x)) (fun _ y =>
      residueMap x.2.val (signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2) y)) ≤ R)
    (_hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ A g, (B g i : Set ℝ) ⊆ b)
    (_he : ∀ g, ∀ i ∈ A g, (B g i).hi * T g i ≤ Erdos366.Rho.top v.resPrime N r s)
    (_hx : ∀ g, ∀ i ∈ A g,
      (arithmetic Z q.p.out (incl v) g 0 (o g i) r s ((B g i).up 0 (T g i))).read
        (fun _ y => modO (v.resPrime.val^r) (signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2) y)) ≤ R) 
    (saving : ℝ) (_credit :
      (u-a) * (fills1679 r₀.B (t.length+1) + ∑ k, owed1683 d p₀ t q z.1 k) + saving ≤
        (∑ g, area1668 (A g) (B g) (o g) (fun i => T g i - a) J) +
          ∑ x : residueSlots1672 E Q, (m x - a) * Real.log (Nat.card (rf186 x.2.val))),
    (R ⊔ Read.tap (up u) (fun _ => signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2))).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*((u-a) * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7)) - saving)) := by
  filter_upwards [column1679 d sys p₀ pr cap Z₀ C shape current seq K cur,
    room1684 d pr p₀ seq J, auxiliary1680 E pr n₀]
    with G value room aux r₀ sharp t len j₀ q h p pp Q v hv κ Z hκ l hl I inst ι ρ b z
      β N r s A B o T m R a u ha hau hu hp hj h₀ hj₁ hn hr hs ho ht hm hy hb he hx saving credit
  let W := baseWidth1514 d pr p₀ G
  let F := W + fills1679 r₀.B (t.length+1) / (Module.finrank ℚ E:ℝ)
  have hF : W ≤ F := le_add_of_nonneg_right
    (div_nonneg (nonneg1689 r₀.B _) (Nat.cast_nonneg _))
  have cancel : (Module.finrank ℚ E:ℝ) * (F - W) = fills1679 r₀.B (t.length+1) := by
    unfold F
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℚ) (M:=E)).ne')]
  obtain ⟨_,eq,sp,lo,hi,_,unit⟩ := prime1585 d sys p₀ pr cap Z₀ C shape current r₀
  rw [eq,← hv] at sp lo hi unit
  have plo : (G:ℝ)^6/2 ≤ Real.log v.resPrime.val := (half_le_self (by positivity)).trans lo
  obtain ⟨hQ,hpQ,hpos,logQ⟩ := aux p pp v.resPrime.val plo
  have ready (σ) := room t q v.resPrime.val plo hi l hl F hF ι z σ h _ (by unfold h; positivity) hpos logQ
  have grid := grid1585 d sys p₀ pr cap Z₀ C shape current r₀ t j₀
  refine account1685 d p₀ t q F h ι ρ b z Z pr l A B o Q T m R grid ?_ ha hau hu
    (fun σ => (ready σ).1) (fun σ => (ready σ).2) hp hj h₀ sp hκ hj₁ hn hr hs (unit l)
    ho hQ (hpQ l) ht hm hy hb he hx saving ?_
  · intro σ x
    exact Finset.expect_le Finset.univ_nonempty fun y _ =>
      pow_le_pow_left₀ (norm_nonneg _) (value r₀ sharp t len j₀ b σ (x.1,ι x.2) y) 2
  · rw [cancel]
    exact credit

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.liveAccount1691
