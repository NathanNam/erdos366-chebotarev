import SK1573Net
import SK1559End
import SK1557End
import SK1570End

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


open Finset Global366.GainLink.Packet 
open scoped BigOperators NumberField
set_option maxHeartbeats 6300000
set_option maxRecDepth 15500

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
    (z : Fin q.p.A × Fin (Count d)) (F h : ℝ) (pr : Finset Nat.Primes) (l : ℕ)
    {H : Type} [Fintype H] (c : slots1557 G → ℝ) (hc : ∀ k, 0 < c k)
    (τ : H → Gal(E/ℚ)) (U : H → Band)
open Erdos366.BatchGate Erdos366.Rho Erdos366.Columns Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem account1573 (ht : t.length = G-1)
    (hF : (Module.finrank ℚ E:ℝ) * (F-W) = ∑ y, (U y).len)
    (hm : ∀ a b, q.p.mix a b = ∏ k, grid1498Wide d t k (q.word a k) (q.word b k))
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (b : Fin (batch G))
    (R : Read Z.series (fun _ => (XZ d q.p).env))
    {a u : ℝ} (ha : 0 ≤ a) (hab : a ≤ u) (hu : u ≤ (G:ℝ)^250)
    (hf : ∀ σ x, (𝔼 y, ‖output1556 d q.p b σ x y‖^2) ≤
      (scale1557 d p₀ t q F x * Real.exp h)^2)
    (hD : ∀ σ, 0 ≤ depth1557 d p₀ t q i z F σ + h - Real.log (modulus pr l))
    (hZ : ∀ σ, ModO.repConstant (RingOfIntegers.basis E) * (v.resPrime.val:ℝ)^(max 1 (Fintype.card L)) ≤
      Real.exp (depth1557 d p₀ t q i z F σ + h - Real.log (modulus pr l)))
    (hp : (prefixes (XZ d q.p) pr l).read Z ≤ R)
    (hj : ∀ y, rank1543 d p₀ t q y < rank1543 d p₀ t q z →
      Read.tap (up u) (fun _ => observed1554 d p₀ t q i y b) ≤ R)
    (h₀ : Read.tap (up a) (fun _ => observed1554 d p₀ t q i z b) ≤ R)
    (sp : Split E v.resPrime.val) (hκ : 0 < κ)
    {N r s : ℕ} (hn : 1 ≤ N) (hr : max 1 (Fintype.card L)+N-1 ≤ r) (hs : r < s)
    (hunit : ¬v.resPrime.val ∣ modulus pr l) :
    let M := matrix1557 d t i
    let J := row1557 d p₀ t q z
    let A := tests1569 d M J τ
    let D := panel1569 d c hc U
    let o := height1569 (H:=H) d M J
    (∀ g, ∀ y ∈ A g, ∀ x ∈ A g, y ≠ x → Disjoint (D y : Set ℝ) (D x : Set ℝ)) →
    (∀ g, ∃ Y : Set ℝ, IsBand Y ∧ SimpleBand (v.resPrime.val:ℝ) Y ∧
      ∀ x ∈ A g, (D x : Set ℝ) ⊆ Y) →
    (∀ g, ∀ x ∈ A g, (D x).hi * u ≤ Erdos366.Rho.top v.resPrime N r s) →
    (∀ g, ∀ x ∈ A g, jet1559 (XZ d q.p) Z g (o g x) r s (D x) u
      (observed1554 d p₀ t q i z b) ≤ R) →
    (R ⊔ Read.tap (up u) (fun _ => observed1554 d p₀ t q i z b)).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*(u-a) *
        ((asFactors1497Wide d p₀ pr t q).width l z.1 + selectedWidth187 d p₀ G i.M z.2 +
          (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7))) := by
  intro M J A D o sep simple energy jets
  choose α V unit eq bound using predict1557 d p₀ t q i z F hm
  have h₁ := charged1570 d q.p b i.M z (fun y => rank1543 d p₀ t q y < rank1543 d p₀ t q z)
    Z pr l A (fun _ => D) o R (depth1557 d p₀ t q i z F) h α V (scale1557 d p₀ t q F)
    unit eq bound hf ha hab hu hD hZ hp hj h₀ sp hκ (le_max_left _ _) hn hr hs hunit
    (sizes1569 d M J τ) sep simple energy jets
  have hn' := net1573 d p₀ t q i z F h pr l c hc τ U ht hF
  rw [← hn']
  exact h₁

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.account1573
