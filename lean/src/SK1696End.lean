import SK1691End
import SK1695End
import SK1559End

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
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366.GainLink.Packet WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.QuotientTerm Erdos366.Paths

theorem savings1696 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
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
      {A B : Type} [Fintype B] {N r s : ℕ}
      (F : Gal(E/ℚ) → Finset A) (D : A → Band) (o : Gal(E/ℚ) → A → ℕ) (W : B → Band)
      (f : Gal(E/ℚ) → B → Fin J → ℝ) (m : residueSlots1672 E Q → ℝ)
      (R : Read Z.series (fun _ => (restrictTo d q.p ι).env)) {a β : ℝ},
    0 ≤ a → 0 ≤ β → a+β ≤ (G:ℝ)^250 →
    let U := restrictTo d q.p ι
    let X := signal U z.1 b (ident1615 E I z.2)
    (prefixes U pr l).read Z ≤ R →
    (∀ j : Fin q.p.A × I, (key1656 d p₀ t q j.1,ρ j.2) < (key1656 d p₀ t q z.1,ρ z.2) →
      Read.tap (up (a+β)) (fun _ => signal U j.1 b (ident1615 E I j.2)) ≤ R) →
    Read.tap (up a) (fun _ => X) ≤ R →
    1 ≤ J → 1 ≤ N → J+N-1 ≤ r → r < s →
    (∀ g, ∀ i ∈ F g, o g i ∈ Set.Icc 1 J) →
    (∀ g c i, f g c i ∈ Set.Icc 0 β) → (∀ x, m x ∈ Set.Icc 0 β) →
    (∀ x, Read.tap (up (a+m x)) (fun _ y => residueMap x.2.val (X y)) ≤ R) →
    (∀ i j, i ≠ j → Disjoint ((Sum.elim D W i : Band) : Set ℝ) ((Sum.elim D W j : Band) : Set ℝ)) →
    (∃ Y : Set ℝ, IsBand Y ∧ SimpleBand (v.resPrime.val:ℝ) Y ∧
      ∀ i, ((Sum.elim D W i : Band) : Set ℝ) ⊆ Y) →
    (∑ g, ∑ i ∈ F g, (o g i:ℝ) * (D i).len) =
      fills1679 r₀.B (t.length+1) + ∑ k, owed1683 d p₀ t q z.1 k →
    (∀ g, ∀ i ∈ F g, (D i).hi * (a+β) ≤ Erdos366.Rho.top v.resPrime N r s ∧
      jet1559 U Z g (o g i) r s (D i) (a+β) X ≤ R) →
    (∀ c, (W c).hi * (a+β) ≤ Erdos366.Rho.top v.resPrime N r s) →
    (∀ g c (i : Fin J), jet1559 U Z g (i.val+1) r s (W c) (a+f g c i) X ≤ R) →
    (R ⊔ Read.tap (up (a+β)) (fun _ => X)).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*(β * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7)) -
        ((∑ g, ∑ c, ∑ i, (W c).len * f g c i) +
          ∑ x : residueSlots1672 E Q, m x * Real.log (Nat.card (rf186 x.2.val))))) := by
  filter_upwards [liveAccount1691 d sys p₀ pr cap Z₀ C shape current seq K cur J n₀]
    with G account r₀ sharp t len j₀ q h p pp Q v hv κ Z hκ l hl I inst ι ρ b z A B inst' N r s F D o W
      f m R a β ha hβ hu U X hp hj h₀ hj₁ hn hr hs ho ht hm hy sep simple bill old top fresh
  let S := (∑ g, ∑ c, ∑ i, (W c).len * f g c i) +
    ∑ x : residueSlots1672 E Q, m x * Real.log (Nat.card (rf186 x.2.val))
  have sub (x : ℝ) (hx : x ∈ Set.Icc 0 β) : a+x ∈ Set.Icc a (a+β) :=
    ⟨le_add_of_nonneg_right hx.1,add_le_add le_rfl hx.2⟩
  have hsub := (show a+β-a = β by ring)
  have useIt := account r₀ sharp t len j₀ p pp hv Z hκ l hl ι ρ b z (N:=N) (r:=r) (s:=s)
    (slots1695 (C:=B) F J) (fun _ => band1695 D W J) (orders1695 (C:=B) o J) (heights1695 (A:=A) J f a β)
    (fun x => a+m x) R ha (le_add_of_nonneg_right hβ) hu hp hj h₀ hj₁ hn hr hs
  suffices bound : (R ⊔ Read.tap (up (a+β)) (fun _ => X)).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*((a+β-a) * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7)) - S)) by
    rw [hsub] at bound
    exact bound
  refine useIt ?_ ?_ (fun x => sub _ (hm x)) hy ?_ ?_ ?_ S ?_
  · rintro g (i|⟨c,i⟩) hi
    · exact ho g i (Finset.inl_mem_disjSum.mp hi)
    · exact ⟨Nat.succ_pos _,i.isLt⟩
  · rintro g (i|⟨c,i⟩) hi
    · exact ⟨le_add_of_nonneg_right hβ,le_rfl⟩
    · exact sub _ (ht g c i)
  · obtain ⟨Y,hY,hS,hU⟩ := simple
    intro g
    refine ⟨Y,hY,hS,?_⟩
    rintro (i|⟨c,j⟩) _
    · exact hU (.inl i)
    · exact hU (.inr c)
  · rintro g (i|⟨c,i⟩) hi
    · exact (old g i (Finset.inl_mem_disjSum.mp hi)).1
    · exact (mul_le_mul_of_nonneg_left (sub _ (ht g c i)).2
        ((W c).pos.trans (W c).lt).le).trans (top c)
  · rintro g (i|⟨c,i⟩) hi
    · exact (old g i (Finset.inl_mem_disjSum.mp hi)).2
    · exact fresh g c i
  · exact debit1695 F D o W J f a β m (fun x => Real.log (Nat.card (rf186 x.2.val)))
      _ hβ (fun g c i => (ht g c i).1) (fun g i hi => (ho g i hi).2) sep bill

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.savings1696
