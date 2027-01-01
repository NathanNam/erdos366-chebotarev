import SK1598Swap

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


open WindowPrice
open scoped NumberField
set_option maxHeartbeats 200000
variable (p : Plan d G) {C : Type} [Fintype C] (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
  (r : Readings E C G) (b : Test E r.env)

omit [IsGalois ℚ E] in
theorem swapBase1598 {Q : TestPrice E} (eq : ∀ T, Q.cost (b+T) = Q.cost (r.background+T))
    (T : Test E r.env) :
    Q.cost ((show Test E r.env from base (swap1598 r b) pr l) + T) =
      Q.cost (base r pr l + T) := by
  have h := eq (r.markers + prefixes r pr l + ground r + T)
  simp only [← add_assoc] at h
  simp only [base,prefixes,ground,literal,swap1598] at h ⊢
  exact h

omit [IsGalois ℚ E] in
theorem swapInc1598 (eq : ∀ T, sys.C.cost (b+T) = sys.C.cost (r.background+T))
    {D : Type} [Fintype D] (M : Matrix D C (𝓞 E)) (h : D → ℝ) :
    increment (swap1598 r b) sys pr l M h = increment r sys pr l M h := by
  have hb := swapBase1598 pr l r b eq 0
  erw [add_zero,add_zero] at hb
  have hw := swapBase1598 pr l r b eq (extension r M h)
  simp only [increment, extension,literal,swap1598] at hw hb ⊢
  exact congrArg₂ (fun x y : ℝ => (x-y) / ((r.A : ℝ) * batch G * r.out.mass)) hw hb

omit [IsGalois ℚ E] in
theorem increment1598 {D : Type} [Fintype D] (M : Matrix D C (𝓞 E)) (h : D → ℝ) :
    increment (restrictTo d (separated1598 d p) j) sys pr l M h =
      increment (restrictTo d p j) sys pr l M h := by
  rw [swapEq1598 d p j]
  exact swapInc1598 sys pr l _ _ (anchored1598 d p j sys.C_transfer) M h

omit [IsGalois ℚ E] in
theorem discrepancy1598 (p₀ : ℕ → ℕ) (M : Rows d) (h : Fin (Count d) → ℝ) :
    discrepancy d (XZ d (separated1598 d p)) sys p₀ pr M h =
      discrepancy d (XZ d p) sys p₀ pr M h := by
  unfold discrepancy XZ
  rw [swapEq1598 d p id]
  apply congrArg (prefixMean G)
  funext k
  have hq := swapInc1598 sys pr k _ _ (anchored1598 d p id sys.C_transfer) M h
  rw [hq]
  simp only [prediction,fee,swap1598]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.swapBase1598
#print axioms Erdos366.Skeleton.Neutral.swapInc1598
#print axioms Erdos366.Skeleton.Neutral.increment1598
#print axioms Erdos366.Skeleton.Neutral.discrepancy1598
