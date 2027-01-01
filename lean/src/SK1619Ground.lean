import SK1617End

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
omit [IsGalois ℚ E]
set_option maxHeartbeats 700000
set_option maxRecDepth 11000
variable {C D I : Type} [Fintype C] [Fintype D] [Fintype I]
  (r : Readings E C G) (M : Matrix D C (𝓞 E)) (h : D → ℝ)
  (N : Matrix I C (𝓞 E)) (k : I → ℝ) {v : FinPlace E} {κ : ℝ}
  (Z : ScaledModel v κ)

theorem cover1619 (pr : Finset Nat.Primes) (l : ℕ)
    (hx : ∀ i, k i ≠ 0 → ∃ j, h j = k i ∧ M j = N i) :
    (base r pr l + extension r N k).read Z ≤ (base r pr l + extension r M h).read Z := by
  have groundLe : (extension r N (fun _ => 0)).read Z ≤ (base r pr l).read Z := by
    have h0 : ground r = extension r (1 : Matrix C C (𝓞 E)) (fun _ => 0) := by
      have hid (i : C) : (1 : Matrix C C (𝓞 E)) i =
          (fun j => if i = j then 1 else 0) := by
        funext j
        exact Matrix.one_apply
      simp only [ground, extension, hid, add_zero]
    rw [base,Test.read_add,h0]
    refine le_sup_of_le_right (dominates1617 r _ _ _ _ Z ?_)
    intro i x y he
    have eq : (1 : Matrix C C (𝓞 E)).mulVec x = (1 : Matrix C C (𝓞 E)).mulVec y :=
      funext fun j => he j le_rfl
    rw [Matrix.one_mulVec, Matrix.one_mulVec] at eq
    rw [eq]
  rw [Test.read_add, Test.read_add]
  refine sup_le le_sup_left (Read.le_iff.mpr fun W u hu => ?_)
  obtain ⟨hb, hm⟩ := World.sees_sup.mp hu
  refine (seesVectors228 r N k Z).mpr ⟨hb.assigns,fun a b i => ?_⟩
  by_cases hi : k i = 0
  · rw [hi]
    exact ((seesVectors228 r N _ Z).mp (hb.mono groundLe)).2 a b i
  · obtain ⟨j,hj,hv⟩ := hx i hi
    rw [← hj,← hv]
    exact ((seesVectors228 r M h Z).mp hm).2 a b j

theorem replace1619 (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    (hx : ∀ i, k i ≠ 0 → ∃ j, h j = k i ∧ M j = N i)
    (hy : ∀ j, h j ≠ 0 → ∃ i, k i = h j ∧ N i = M j) :
    increment r sys pr l M h = increment r sys pr l N k := by
  have hc : sys.C.cost (base r pr l + extension r M h) =
      sys.C.cost (base r pr l + extension r N k) :=
    sys.C_transfer.cost_congr fun V =>
      le_antisymm (cover1619 r N k M h V pr l hy) (cover1619 r M h N k V pr l hx)
  rw [increment, increment, hc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cover1619
#print axioms Erdos366.Skeleton.Neutral.replace1619
