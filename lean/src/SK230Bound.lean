import SK230Exact
import SK230Heat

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



open scoped BigOperators
open WindowPrice
variable {C : Type} [Fintype C] (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

omit [IsGalois ℚ E] in
theorem warm230 (v : FinPlace E) (w : Fin p.A → ℝ) (l : ℕ) {B : ℝ}
    (h : |discrepancy230 d p j pr sys.C w l| ≤ B) :
    |discrepancy230 d p j pr (sys.W v p.κ₀) w l| ≤ B + heat230 d p j v := by
  let x := discrepancy230 d p j pr (sys.W v p.κ₀) w l
  let y := discrepancy230 d p j pr sys.C w l
  have he : |x-y| ≤ heat230 d p j v := by
    simp only [x,y,discrepancy230,sub_sub_sub_cancel_right]
    exact temperature230 d p j sys pr v l
  change |x| ≤ _
  calc
    _ = |y+(x-y)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h he)

omit [IsGalois ℚ E] in
/-- The positive-scale cost now requires cold estimates only within
the two end intervals, plus one prefix-independent marker price. -/
theorem reserve230 (v : FinPlace E) (w : Fin p.A → ℝ) (k : ℕ) (B : ℝ)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      |discrepancy230 d p j pr sys.C w i| ≤ B ∧
      |discrepancy230 d p j pr sys.C w (G^40+i)| ≤ B) :
    |prefixMean G (fun l =>
      reserveError (restrictTo d p j) pr (sys.W v p.κ₀) l k)| ≤
      (2*k*(B + heat230 d p j v))/(G:ℝ)^40 := by
  simp only [difference230 d p j pr (sys.W v p.κ₀) (sys.W_transfer v p.pos) w]
  refine telescope230 G k _ _ ?_
  intro i hi hi'
  obtain ⟨h₁,h₂⟩ := hb i hi hi'
  exact ⟨warm230 d p j sys pr v w i h₁,warm230 d p j sys pr v w _ h₂⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.warm230
#print axioms Erdos366.Skeleton.Neutral.reserve230
