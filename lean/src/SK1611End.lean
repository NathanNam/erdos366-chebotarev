import SK232End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 690000
set_option maxRecDepth 12000
variable (p : Plan d G) {C D Y I : Type} [Fintype C] [Fintype D] [Fintype Y] [Fintype I]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

theorem split1611 (M : Matrix I C (𝓞 E)) (hm : Function.Bijective M.mulVec)
    (h : I → ℝ) (hh : ∀ i, 0 ≤ h i) (k : D → ℝ) (hk : ∀ i, 0 ≤ k i) :
    increment (restrictTo d p j) sys pr l (pad232 e M) (Sum.elim h k) =
      increment (restrictTo d p (j ∘ fun i => e (.inl i))) sys pr l M h +
      increment (restrictTo d p (j ∘ fun i => e (.inr i))) sys pr l
        (1 : Matrix D D (𝓞 E)) k := by
  have hi : ∀ i : I ⊕ D, 0 ≤ Sum.elim h k i := by
    rintro (i|i)
    · exact hh i
    · exact hk i
  have one : Function.Bijective (1 : Matrix D D (𝓞 E)).mulVec := by
    rw [show (1 : Matrix D D (𝓞 E)).mulVec = id from funext fun x => Matrix.one_mulVec x]
    exact Function.bijective_id
  rw [absorb232 _ _ _ _ _ (padBijective232 e M hm) _ hi,
    absorb232 _ _ _ _ M hm h hh,absorb232 _ _ _ _ _ one k hk]
  have eq := splitValue232 d p j e sys pr l M h k
  have zero := splitValue232 d p j e sys pr l M (fun _ => 0) (fun _ => 0)
  have hz : Sum.elim (fun _ : I => (0:ℝ)) (fun _ : D => 0) = fun _ => 0 := by
    funext z
    cases z <;> rfl
  simp only [hz,add_zero] at zero
  exact (congrArg₂ (fun x y : ℝ => x - y) eq zero).trans (by
    exact (show ∀ x y z w : ℝ, (x+y)-(z+w) = (x-z)+(y-w) by intros;ring) _ _ _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1611
