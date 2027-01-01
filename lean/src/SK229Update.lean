import SK228Taps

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
variable {I X : Type} [Fintype I] [Finite X] [Nonempty X] {A : Env X}
  (P : Test E A) (T : I → Tap E A)

/-- Prefix of a sweep, including every initial reading. -/
def readings229 (x : I → ℝ) := P + ∑ i, Test.tap (T i) (x i)

omit [IsGalois ℚ E] in
theorem update229 (x : I → ℝ) (j : I) (b : ℝ) (hb : x j ≤ b)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (readings229 P T (Function.update x j b)).read Z =
      (readings229 P T x).read Z ⊔ (T j).read Z b := by
  simp only [readings229,Test.read_add,Test.read_sum,Test.read_tap,sup_assoc]
  apply congrArg (fun q => P.read Z ⊔ q)
  have hj : (T j).read Z b ≤
      Finset.univ.sup (fun i => (T i).read Z (Function.update x j b i)) := by
    exact le_trans (by rw [Function.update_self] : (T j).read Z b ≤
      (T j).read Z (Function.update x j b j)) (Finset.le_sup
        (f := fun i => (T i).read Z (Function.update x j b i)) (Finset.mem_univ j))
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_mono_fun
    fun i _ => Tap.read_mono Z (T i) ?_) hj)
  · by_cases h : i = j
    · subst i
      rw [Function.update_self]
      exact le_sup_right
    rw [Function.update_of_ne h]
    exact le_trans (Finset.le_sup (f := fun i => (T i).read Z (x i))
      (Finset.mem_univ i)) le_sup_left
  · by_cases h : i = j
    · simpa [h] using hb
    exact le_of_eq (Function.update_of_ne h b x).symm

omit [IsGalois ℚ E] in
theorem present229 (x : I → ℝ) (j : I) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (T j).read Z (x j) ≤ (readings229 P T x).read Z := by
  simp only [readings229,Test.read_add,Test.read_sum,Test.read_tap]
  exact (Finset.le_sup (f := fun i => (T i).read Z (x i)) (Finset.mem_univ j)).trans
    le_sup_right

omit [IsGalois ℚ E] [NumberField E] [Finite X] [Nonempty X] in
theorem pureReadings229 (hp : P.Pure) (x : I → ℝ) : (readings229 P T x).Pure := by
  refine (Test.all_add ..).mpr ⟨hp,Test.Taps.pure ?_⟩
  simp only [Test.Taps,Test.all_sum,Test.all_tap,implies_true]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.readings229
#print axioms Erdos366.Skeleton.Neutral.update229
#print axioms Erdos366.Skeleton.Neutral.present229
#print axioms Erdos366.Skeleton.Neutral.pureReadings229
