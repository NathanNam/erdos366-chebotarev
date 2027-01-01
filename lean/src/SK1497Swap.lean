import SK1495End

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


open Finset
theorem swap1497 {K I B C : Type} [Fintype K]
    (u : B ≃ (K → I)) (v : C ≃ (K → I)) (j : K) :
    ∃ e : B × I ≃ C × I, ∀ (f g : K → I → ℝ) (a b : I → ℝ),
      f j = b → g j = a → (∀ i, i ≠ j → f i = g i) →
      ∀ z : B × I, (∑ i, f i (u z.1 i)) + a z.2 =
        (∑ i, g i (v (e z).1 i)) + b (e z).2 := by
  let p : (K → I) × I → (K → I) × I :=
    fun z => ((fun i => if i = j then z.2 else z.1 i), z.1 j)
  have inv : Function.Involutive p := by
    intro z
    refine Prod.ext (funext fun i => ?_) ?_
    · by_cases h : i = j
      · subst i
        simp [p]
      · simp [p,h]
    · simp [p]
  let T : (K → I) × I ≃ (K → I) × I := ⟨p,p,inv,inv⟩
  let e := (u.prodCongr (Equiv.refl I)).trans (T.trans (v.symm.prodCongr (Equiv.refl I)))
  refine ⟨e,?_⟩
  intro f g a b hf hg h z
  have h₁ : v (e z).1 = fun i => if i = j then z.2 else u z.1 i :=
    v.apply_symm_apply _
  have atj : v (e z).1 j = z.2 := (congrFun h₁ j).trans (ite_eq_left rfl)
  have h₂ : (e z).2 = u z.1 j := rfl
  have ho : (∑ i ∈ univ.erase j, f i (u z.1 i)) =
      ∑ i ∈ univ.erase j, g i (v (e z).1 i) := by
    refine sum_congr rfl fun i hi => ?_
    have hn := (mem_erase.mp hi).1
    have away : v (e z).1 i = u z.1 i := (congrFun h₁ i).trans (ite_eq_right hn)
    rw [h i hn,away]
  rw [← sum_erase_add _ (fun i => f i (u z.1 i)) (mem_univ j),
    ← sum_erase_add _ (fun i => g i (v (e z).1 i)) (mem_univ j),ho,hf,hg,h₂,atj,add_right_comm]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.swap1497
