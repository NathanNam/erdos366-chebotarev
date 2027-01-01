import SK1781Change
import SK1781Frame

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


open Erdos366.Rho Global366.GainLink.Packet Set
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (r : Readings E (Padded d ⊕ Coord n S) G)
theorem request1781 (hκ : 0 < κ) (g : Gal(E/ℚ)) (j : ℕ)
    (hj : j ≤ Fintype.card L) (D : Band) {H : ℝ} (hh : 0 ≤ H)
    (N prec root : ℕ) (hN : 1 ≤ N) (hp : Fintype.card L + N - 1 ≤ prec)
    (hr : prec < root) (ht : D.hi * H ≤ top v.resPrime N prec root)
    {β : Type} [Finite β] (topMin : ℝ) (leaves : β → ℝ)
    (N₀ : ℕ) (p₀ : ℕ → ℕ) (r₀ : ℕ → ℕ → ℕ)
    (ok : ℕ → ℕ → ℕ → Prop)
    (cofinal : ∀ᶠ M : ℕ in atTop, ∀ l m : ℕ, max 1 (Fintype.card L) + M - 1 ≤ l →
      l < m → M ≤ v.resPrime.val ^ (m - l) → ok M l m) :
    ∃ M l m : ℕ, 1 ≤ M ∧ N ≤ M ∧ N₀ ≤ M ∧ prec ≤ l ∧ p₀ M ≤ l ∧
      root ≤ m ∧ r₀ M l ≤ m ∧ max 1 (Fintype.card L) + M - 1 ≤ l ∧
      l < m ∧ M ≤ v.resPrime.val ^ (m - l) ∧
      topMin ≤ top v.resPrime M l m ∧ (∀ i, leaves i ≤ top v.resPrime M l m) ∧
      ok M l m ∧ ∀ X : r.Ω → 𝓞 E, r.env.Typed r.out X →
        jetReading d r Z g j prec root (Icc D.lo D.hi) H X = jet1559 r Z g j l m D H X := by
  obtain ⟨M,l,m,pos,lo,lp,lr,lg,lt,pow,th,leaves',good⟩ :=
    frame1781 v.resPrime (max 1 (Fintype.card L)) topMin leaves (max N N₀)
      (fun M => max prec (p₀ M)) (fun M l => max root (r₀ M l)) ok cofinal
  obtain ⟨nm,n₀⟩ := max_le_iff.mp lo
  obtain ⟨pl,pl'⟩ := max_le_iff.mp lp
  obtain ⟨rm,rm'⟩ := max_le_iff.mp lr
  refine ⟨M,l,m,pos,nm,n₀,pl,pl',rm,rm',lg,lt,pow,th,leaves',good,?_⟩
  intro X hX
  have power : (N:ℝ) ≤ (v.resPrime.val:ℝ) ^ (m-l) := by exact_mod_cast nm.trans pow
  have high : D.hi * H ≤ top v.resPrime N l m := by
    refine ht.trans ?_
    unfold top
    rw [min_eq_left power]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _)
      (OAI.NumberTheory.Beal.Jets.log_prime_pos v.resPrime).le
  exact change1781 r Z g hκ (le_trans (by decide : 1 ≤ 2) d.twoLeaves) hj hN
    hp hr pl lt D hh ht high X hX

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.request1781
