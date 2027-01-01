import SK1158Joint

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


open Erdos366.Noise
set_option maxHeartbeats 2100000
variable {F B : Type} [Field F] [Field B] [CharZero B] [IsAlgClosed B]
    (σ : F →+* B) (P : Finset Nat.Primes) (b : ℕ)

theorem roots1160 (w : P → F) (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1)) :
    ∃ v : P → F, (∀ p : P, IsPrimitiveRoot (v p) (gridSize b p.val - 1)) ∧
      ∀ p : P, σ (v p) = Seed.root B p.val (index995 p.val b) := by
  have h (p : P) : ∃ y : F, IsPrimitiveRoot y (gridSize b p.val - 1) ∧
      σ y = Seed.root B p.val (index995 p.val b) := by
    have hpos : 0 < gridSize b p.val - 1 := by
      rw [← size1134]
      exact Nat.sub_pos_of_lt (Seed.one_lt_q _ _)
    let _ : NeZero (gridSize b p.val - 1) := ⟨hpos.ne'⟩
    have hp := primitive1135 P b B p
    have hσ : IsPrimitiveRoot (σ (w p)) (gridSize b p.val - 1) :=
      (hw p).map_of_injective σ.injective
    obtain ⟨i,_,hi⟩ := hσ.eq_pow_of_pow_eq_one hp.pow_eq_one
    have he : σ (w p ^ i) = Seed.root B p.val (index995 p.val b) := by
      rw [map_pow]; exact hi
    refine ⟨w p ^ i,?_,he⟩
    have hm : IsPrimitiveRoot (σ (w p ^ i)) (gridSize b p.val - 1) := by rw [he];exact hp
    exact hm.of_map_of_injective σ.injective
  choose v hv hv' using h
  exact ⟨v,hv,hv'⟩

theorem word1160 (w : P → F) (h : ∀ p : P, σ (w p) = Seed.root B p.val (index995 p.val b))
    (u : letters996 P b) :
    σ (word1135 P b w u) = symbol996 P b B u := by
  rw [← source1135, word1135, word1135, map_prod]
  exact Finset.prod_congr rfl fun p _ => by rw [map_pow, h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.roots1160
#print axioms Erdos366.Skeleton.Neutral.word1160
