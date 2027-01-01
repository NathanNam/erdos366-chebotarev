import SK1496MixedA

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
open scoped BigOperators

variable (r : TestIndex d ⊕ Current d ≃ Fin (Count d))
  (M : Matrix (TestIndex d) (Current d) (𝓞 E))

open WindowPrice

omit [IsGalois ℚ E] in
theorem actualMix1496 (s : Readings E (Alphabet d) G)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ) (h : TestIndex d → ℝ) :
    let k := Sum.elim h (fun _ : Current d => (0:ℝ)) ∘ r.symm
    increment s sys pr l (allMix1496 d r M) k =
      increment s sys pr l (mixedRows d M) h := by
  intro k
  let N : Matrix (Current d) (Alphabet d) (𝓞 E) :=
    Matrix.of fun b c => if (.inr (.inr b) : Alphabet d) = c then 1 else 0
  have split : extension s (allMix1496 d r M) k =
      extension s (mixedRows d M) h + extension s N (fun _ => 0) := by
    unfold extension
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← r.sum_comp, Fintype.sum_sum_type]
    simp only [leftMix1496,rightMix1496,k,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr]
    rfl
  simp only [increment]
  rw [split,← add_assoc]
  have eq : sys.C.cost (base s pr l + extension s (mixedRows d M) h +
      extension s N (fun _ => 0)) = sys.C.cost (base s pr l + extension s (mixedRows d M) h) := by
    apply sys.C_transfer.cost_congr
    intro L
    have sub : (extension s N (fun _ => 0)).read L ≤ (ground s).read L := by
      simp only [extension,ground,Test.read_sum,add_zero]
      refine Finset.sup_mono_fun fun a _ => Finset.sup_mono_fun fun b _ => ?_
      refine Finset.sup_le fun i _ => ?_
      exact Finset.le_sup (f := fun c : Alphabet d =>
        (Test.tap (literal s a b (fun j => if c = j then 1 else 0)) (s.floor a)).read L)
        (Finset.mem_univ (.inr (.inr i) : Alphabet d))
    simp only [base,Test.read_add]
    exact sup_eq_left.mpr (sub.trans (le_sup_right.trans le_sup_left))
  rw [eq]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actualMix1496
