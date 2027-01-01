import SK232Sum
import SK232Absorb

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
open scoped BigOperators
variable (p : Plan d G) {C D Y I : Type} [Fintype C] [Fintype D] [Fintype Y] [Fintype I]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

omit [IsGalois ℚ E] in
/-- The two complete cost evaluations differ by exactly the observed
increment on the retained alphabet. The other columns contribute
nothing to the change. The fixed debit can include all capacities. -/
theorem padding232 (M : Matrix I C (𝓞 E)) (hm : Function.Bijective M.mulVec)
    (h : I → ℝ) (hh : ∀ i, 0 ≤ h i) (c : ℝ) :
    let f : C → Y := fun i => e (.inl i)
    let V := value228 (restrictTo d p j) sys pr l (pad232 e M) c
    increment (restrictTo d p (j ∘ f)) sys pr l M h =
      V (fun i => p.floor i.1 + Sum.elim h (fun _ => 0) i.2) - V (fun i => p.floor i.1) := by
  intro f V
  have h₁ := splitValue232 d p j e sys pr l M h (fun _ => 0)
  have h₀ := splitValue232 d p j e sys pr l M (fun _ => 0) (fun _ => 0)
  have hz : Sum.elim (fun _ : I => (0:ℝ)) (fun _ : D => 0) = fun _ => 0 := by
    funext z
    cases z <;> rfl
  rw [absorb232 _ _ _ _ M hm h hh]
  change value228 (restrictTo d p (j ∘ f)) sys pr l M 0 (fun i => p.floor i.1 + h i.2) -
    value228 (restrictTo d p (j ∘ f)) sys pr l M 0 (fun i => p.floor i.1) = _
  have shift (u : Fin p.A × (I ⊕ D) → ℝ) :
      V u = value228 (restrictTo d p j) sys pr l (pad232 e M) 0 u - c := by
    simp only [V,value228,sub_zero]
  simp only [hz,add_zero] at h₀
  erw [shift,shift,h₁,h₀]
  simp only [f,value228,sub_zero,add_zero]
  symm
  rw [sub_sub_sub_cancel_right]
  exact @add_sub_add_right_eq_sub ℝ _ _ _ _

omit [IsGalois ℚ E] in
theorem retained232 (M : Matrix I C (𝓞 E)) (hm : Function.Bijective M.mulVec)
    (h : I → ℝ) (hh : ∀ i, 0 ≤ h i) :
    increment (restrictTo d p j) sys pr l (pad232 e M) (Sum.elim h (fun _ => 0)) =
      increment (restrictTo d p (j ∘ fun i => e (.inl i))) sys pr l M h := by
  have hi : ∀ i : I ⊕ D, 0 ≤ Sum.elim h (fun _ => 0) i := by
    rintro (i|i)
    · exact hh i
    · exact le_rfl
  rw [absorb232 _ _ _ _ _ (padBijective232 e M hm) _ hi]
  exact (padding232 d p j e sys pr l M hm h hh 0).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padding232
#print axioms Erdos366.Skeleton.Neutral.retained232
