import SK175Selected
import SK171Pieces
import AF21Uniform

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (q : ∀ G : ℕ, Plan d G)

/-- The height threshold in the ordered comparison is reached for the
actual residual height, uniformly over all prefix exponents and floors. -/
theorem above178 (hg : geometry d q) (hp : p ∈ b.pr) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ g : ℕ in atTop, ∀ l : ℕ, l ≤ g^40 → ∀ i,
      Erdos366.Fibres.High v.val.resPrime C (modulus b.pr l)
        ((g:ℝ)^250 - (q g).floor i) := by
  have hp' : v.val.resPrime ∈ b.pr := (Subtype.ext v.property : v.val.resPrime = p).symm ▸ hp
  obtain ⟨A,_,_,h₀⟩ := hg.1
  filter_upwards [prefixDepth v.val.resPrime C hc, h₀,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 3 A))] with g h h' hA
  intro l hl i
  have hx := (abs_le.mp (h'.2.2.2.2 i)).2
  have h1 : 1 ≤ (g:ℝ) := by linarith [(le_max_left (3:ℝ) A).trans hA.le]
  have hn : 0 ≤ (g:ℝ) := by positivity
  have h₂ : A * g ≤ (g:ℝ)^60 := calc
    _ ≤ (g:ℝ) * g := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA.le) hn
    _ = (g:ℝ)^2 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have h₆ : (g:ℝ)^6 ≤ (g:ℝ)^60 := pow_le_pow_right₀ h1 (by decide)
  have h₃ : 3 * (g:ℝ)^60 ≤ (g:ℝ)^250 := calc
    _ ≤ (g:ℝ) * (g:ℝ)^60 := mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hA.le) (by positivity)
    _ = (g:ℝ)^61 := (pow_succ' _ 60).symm
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  change C * (1 + Erdos366.Scalar.valP v.val.resPrime (modulus b.pr l)) < _
  rw [modulusVal v.val.resPrime b.pr hp' l]
  linarith only [h l hl,hx,h₂,h₆,h₃]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.above178
