import SK1158Rig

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


open Finset Erdos366.Noise
open scoped BigOperators
set_option maxHeartbeats 3000000
variable {A B C S : Type} (s₀ : S)

abbrev freshX1158 (A B C S : Type) := (A × (S × Bool → B)) × C
abbrev rest1158 (A B C : Type) (s₀ : S) :=
  (A × ({i : S × Bool // i ≠ (s₀,false)} → B)) × C

def head1158 (B : Type) (s : S) :
    (S × Bool → B) ≃ B × ({i : S × Bool // i ≠ (s₀,false)} → B) :=
  (Equiv.arrowCongr (Equiv.swap (s₀,false) (s,false)) (Equiv.refl B)).trans
    (Equiv.piSplitAt (s₀,false) (fun _ => B))

def split1158 (s : S) : freshX1158 A B C S ≃ rest1158 A B C s₀ × B where
  toFun u := (((u.1.1,(head1158 s₀ B s u.1.2).2),u.2),(head1158 s₀ B s u.1.2).1)
  invFun u := ((u.1.1.1,(head1158 s₀ B s).symm (u.2,u.1.1.2)),u.1.2)
  left_inv u := by simp
  right_inv u := by simp

theorem firstNoise1158 (s : S) (u : freshX1158 A B C S) :
    (split1158 s₀ s u).2 = u.1.2 (s,false) := by
  change u.1.2 ((Equiv.swap (s₀,false) (s,false)).symm (s₀,false)) = _
  simp

theorem sourceMean1158 [Fintype A] [Fintype S] [Fintype B] [Fintype C] [Nonempty C]
    [Nonempty B] (x : A → ℝ) :
    (𝔼 j : rest1158 A B C s₀, x j.1.1) = 𝔼 j, x j := by
  unfold rest1158
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]

variable {F : Type} [Field F] (P : Finset Nat.Primes) (b : ℕ) (w : P → F)

theorem freshPair1158 (x : S → A → F)
    (s : S) (u : freshX1158 A (letters996 P b) C S) (i : Bool) :
    coeff1158 P b w (split1158 s₀) (fun j t => x j t.1.1)
      (fun j r => r.1.2 (j,true)) s i u =
    if i then word1135 P b w (u.1.2 (s,true))
      else x s u.1.1 + word1135 P b w (u.1.2 (s,false)) := by
  rw [coeff1158,firstNoise1158]
  rfl

include s₀ in
theorem sizeGrid1158 [Finite A] [Finite C] [Finite S] [Nonempty A] [Nonempty C]
    [Nonempty P] : b^2 ≤ Nat.card (freshX1158 A (letters996 P b) C S) := by
  let j : letters996 P b → freshX1158 A (letters996 P b) C S :=
    fun a => ((Classical.ofNonempty,fun _ => a),Classical.ofNonempty)
  have hi : Function.Injective j :=
    fun _ _ h => congrArg (fun u => u.1.2 (s₀,false)) h
  refine le_trans ?_ (Nat.card_le_card_of_injective j hi)
  rw [card996]
  obtain ⟨p⟩ := ‹Nonempty P›
  have ht : b^2 ≤ size995 p.val b := by exact_mod_cast (bounds995 p.val b).1
  exact ht.trans (single_le_prod (fun q _ => (Seed.one_lt_q q.val (index995 q.val b)).le)
    (mem_univ p))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.freshX1158
#print axioms Erdos366.Skeleton.Neutral.rest1158
#print axioms Erdos366.Skeleton.Neutral.head1158
#print axioms Erdos366.Skeleton.Neutral.split1158
#print axioms Erdos366.Skeleton.Neutral.firstNoise1158
#print axioms Erdos366.Skeleton.Neutral.sourceMean1158
#print axioms Erdos366.Skeleton.Neutral.freshPair1158
#print axioms Erdos366.Skeleton.Neutral.sizeGrid1158
