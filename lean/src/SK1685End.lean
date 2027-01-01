import SK1683End
import SK1676End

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

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (F h : ℝ) {I : Type} [Fintype I]
    (ι : I → Alphabet d) (ρ : I ≃ Fin (Fintype.card I)) (b : Fin (batch G)) (z : Fin q.p.A × I)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (pr : Finset Nat.Primes) (l : ℕ)
    {β : Type} {j N r s : ℕ}
    (A : Gal(E/ℚ) → Finset β) (B : Gal(E/ℚ) → β → Band) (o : Gal(E/ℚ) → β → ℕ)
    (Q : Finset ℕ) (T : Gal(E/ℚ) → β → ℝ) (m : residueSlots1672 E Q → ℝ)

theorem account1685 (R : Read Z.series (fun _ => (restrictTo d q.p ι).env))
    (mix : ∀ a b, q.p.mix a b = ∏ k, grid1498Wide d t k (q.word a k) (q.word b k))
    (hf : ∀ σ x, (𝔼 y, ‖output1676 d q.p ι b σ x y‖^2) ≤
      (scale1557 d p₀ t q F (x.1,ι x.2) * Real.exp h)^2)
    {a u : ℝ} (ha : 0 ≤ a) (hab : a ≤ u) (hu : u ≤ (G:ℝ)^250)
    (hD : ∀ σ, 0 ≤ span1682 d p₀ t q F ι z σ + h - Real.log (modulus pr l))
    (hZ : ∀ σ, ModO.repConstant (RingOfIntegers.basis E) * ((v.resPrime.val:ℝ)^j * ∏ q ∈ Q, (q:ℝ)) ≤
      Real.exp (span1682 d p₀ t q F ι z σ + h - Real.log (modulus pr l)))
    (hp : (prefixes (restrictTo d q.p ι) pr l).read Z ≤ R)
    (hj : ∀ j : Fin q.p.A × I, (key1656 d p₀ t q j.1,ρ j.2) < (key1656 d p₀ t q z.1,ρ z.2) →
      Read.tap (up u) (fun _ => signal (restrictTo d q.p ι) j.1 b (ident1615 E I j.2)) ≤ R)
    (h₀ : Read.tap (up a) (fun _ => signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2)) ≤ R)
    (sp : Split E v.resPrime.val) (hκ : 0 < κ) (hj₁ : 1 ≤ j)
    (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs₁ : r < s)
    (hunit : ¬v.resPrime.val ∣ modulus pr l)
    (ho : ∀ g, ∀ i ∈ A g, o g i ∈ Set.Icc 1 j)
    (hQ : ∀ q ∈ Q, q ≠ 0 ∧ q ≠ v.resPrime.val)
    (hpQ : ∀ x : residueSlots1672 E Q, residueMap x.2.val (modulus pr l : 𝓞 E) ≠ 0)
    (ht : ∀ g, ∀ i ∈ A g, T g i ∈ Set.Icc a u)
    (hm : ∀ x, m x ∈ Set.Icc a u)
    (hy : ∀ x, Read.tap (up (m x)) (fun _ y =>
      residueMap x.2.val (signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2) y)) ≤ R)
    (hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ A g, (B g i : Set ℝ) ⊆ b)
    (he : ∀ g, ∀ i ∈ A g, (B g i).hi * T g i ≤ Erdos366.Rho.top v.resPrime N r s)
    (hx : ∀ g, ∀ i ∈ A g,
      (arithmetic Z q.p.out (incl v) g 0 (o g i) r s ((B g i).up 0 (T g i))).read
        (fun _ y => modO (v.resPrime.val^r) (signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2) y)) ≤ R) 
    (saving : ℝ) (credit :
      (u-a) * ((Module.finrank ℚ E:ℝ)*(F-W) + ∑ k, owed1683 d p₀ t q z.1 k) + saving ≤
        (∑ g, area1668 (A g) (B g) (o g) (fun i => T g i - a) j) +
          ∑ x : residueSlots1672 E Q, (m x - a) * Real.log (Nat.card (rf186 x.2.val))) :
    (R ⊔ Read.tap (up u) (fun _ => signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2))).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*((u-a) * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7)) - saving)) := by
  choose c V supp eq bound using identity1682 d p₀ t q F ι mix ρ z
  have upper := charged1676 d q.p ι b (ident1615 E I) z
    (fun y => (key1656 d p₀ t q y.1,ρ y.2) < (key1656 d p₀ t q z.1,ρ z.2)) Z pr l A B o Q T m R
    (span1682 d p₀ t q F ι z) h c V (fun x => scale1557 d p₀ t q F (x.1,ι x.2))
    supp eq bound hf ha hab hu hD hZ hp hj h₀ sp hκ hj₁ hn hr hs₁ hunit ho hQ hpQ ht hm hy hb he hx
  refine upper.trans ?_
  rw [Asymptotic.const_le,balance1683 d p₀ t q F ι h pr l z]
  apply mul_le_mul_of_nonneg_left _ q.p.out.mass_pos.le
  linarith only [credit]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.account1685
