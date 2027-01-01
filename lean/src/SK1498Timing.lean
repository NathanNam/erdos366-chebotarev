import SK1498After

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
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable {K I B C R : Type} [Fintype K] [CommRing R] [DecidableEq I]
  (w : B ≃ (K → I)) (u : C ≃ (K → I)) (j : K)
  (A A' : K → Matrix I I R) (U : Matrix I I R)

omit [DecidableEq I] in
theorem timing1498 (j : K) 
    (e : B × I ≃ I × Part1498 I j)
    (f : C × I ≃ I × Part1498 I j)
    (he : ∀ z, (e z).1 = w z.1 j ∧ (∀ i, (e z).2.1 i = w z.1 i.val) ∧ (e z).2.2 = z.2)
    (hf : ∀ z, (f z).1 = z.2 ∧ (∀ i, (f z).2.1 i = u z.1 i.val) ∧ (f z).2.2 = u z.1 j)
    (a a' : K → I → ℝ) (h : I → ℝ)
    (hj : a j = 0) (ht : a' j = h) (hs : ∀ k, k ≠ j → a' k = a k)
    (i : I × Part1498 I j) :
    (∑ k, a k (w (e.symm i).1 k)) + h (e.symm i).2 =
      ∑ k, a' k (u (f.symm i).1 k) := by
  have h₀ := he (e.symm i)
  have h₁ := hf (f.symm i)
  rw [Equiv.apply_symm_apply] at h₀ h₁
  have h' : (∑ k : {k : K // k ≠ j}, a' k.val (u (f.symm i).1 k.val)) =
      ∑ k : {k : K // k ≠ j}, a k.val (w (e.symm i).1 k.val) :=
    Finset.sum_congr rfl fun k _ => by rw [hs _ k.property,← h₁.2.1 k,h₀.2.1 k]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j,Fintype.sum_eq_add_sum_subtype_ne
    (fun k => a' k (u (f.symm i).1 k)) j,ht,hj,h',← h₀.2.2,← h₁.2.2,Pi.zero_apply,zero_add,add_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.timing1498
