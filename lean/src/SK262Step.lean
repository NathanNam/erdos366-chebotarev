import SK262Literal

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


open WindowPrice Finset
open scoped BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 7200000

variable {C D : Type} [Fintype C] [Fintype D] (r : Readings E C G)
  (M : Matrix D C (𝓞 E)) (pr : Finset Nat.Primes) (l : ℕ)

/-- A sweep in any order. The prefix alone supplies the advice, so
the earlier comparison rows need not be used. -/
theorem step262 (v : FinPlace E) (ord : cells229 r D ≃ Fin (Fintype.card (cells229 r D)))
    (s t w : Fin r.A × D → ℝ) (R e : ℝ)
    (W : cells229 r D → (E →+* ℂ) → ℝ)
    (hst : s ≤ t) (ht : ∀ i, t i ≤ (G:ℝ)^250)
    (hm : ∀ (i : cells229 r D) (φ : E →+* ℂ),
      (𝔼 x, ‖φ (signal r i.1.1 i.2 (M i.1.2) x)‖^2) ≤ Real.exp (W i φ)^2)
    (hr : ∀ i, (t i.1 - s i.1) * rate262 (W i) (modulus pr l) ≤
      (t i.1 - s i.1) * (w i.1 + R) + e) :
    step229 r M pr l v ord s t w R e := by
  intro i κ _ Z X row hs _
  have ha : (prefixes r pr l).read Z ≤ X := by
    dsimp only [X,readings229,prior228]
    rw [Test.read_add,Test.read_add]
    exact le_sup_right.trans le_sup_left
  refine (literal262 r pr l Z i.1.1 i.2 (M i.1.2) X (W i) (hst i.1) (ht i.1)
    ha hs (hm i)).trans (Asymptotic.const_le.mpr ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hr i) r.out.mass_pos.le

theorem ordered262 (v : FinPlace E) (ord : cells229 r D ≃ Fin (Fintype.card (cells229 r D)))
    (s t w : Fin r.A × D → ℝ) (R e : ℝ)
    (W : cells229 r D → (E →+* ℂ) → ℝ)
    (hst : s ≤ t) (ht : ∀ i, t i ≤ (G:ℝ)^250)
    (hm : ∀ (i : cells229 r D) (φ : E →+* ℂ),
      (𝔼 x, ‖φ (signal r i.1.1 i.2 (M i.1.2) x)‖^2) ≤ Real.exp (W i φ)^2)
    (hr : ∀ i, rate262 (W i) (modulus pr l) ≤ w i.1 + R) (he : 0 ≤ e) :
    step229 r M pr l v ord s t w R e :=
  step262 r M pr l v ord s t w R e W hst ht hm fun i =>
    (mul_le_mul_of_nonneg_left (hr i) (sub_nonneg.mpr (hst i.1))).trans
      (le_add_of_nonneg_right he)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step262
#print axioms Erdos366.Skeleton.Neutral.ordered262
