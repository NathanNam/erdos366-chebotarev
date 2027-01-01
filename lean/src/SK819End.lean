import SK818End
import SK802End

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


open Finset Real Erdos366.Register
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {k l : ℕ} (s : Spacing.Data k) (t : Spacing.Data l)

theorem reflect819 (a b : ℝ) : rawOne (-b,-a) = rawOne (a,b) := by
  simp only [rawOne,neg_sub_neg,log_neg_eq_log]
  ring

theorem sign819 (i : Fin k) : rawOne (s.q i,s.p i) = rawOne (interval802 s i) := by
  simp only [Spacing.Data.p,Spacing.Data.q,interval802]
  split
  · exact reflect819 _ _
  rfl

theorem signed819
    (he : ∀ F : ℝ → ℝ, (∑ i, (F (s.b i) - F (s.a i))) =
      ∑ j, (F (t.b j) - F (t.a j))) :
    s.r = t.r ∧ interaction802 s = interaction802 t := by
  have h := fee817 univ (fun _ : Fin k => ()) (interval802 s)
    univ (fun _ : Fin l => ()) (interval802 t) (fun F => he (F ()))
    (kernel818 id) (same818 id) (fun i _ => (s.width i).le) (fun j _ => (t.width j).le)
  simp [formula818] at h
  refine ⟨he id,?_⟩
  simp only [interaction802,sign819]
  exact congrArg (· / (2:ℝ)) h

theorem split819 {I : Type} [Fintype I] (a b c : ℝ) (A B : I → ℝ)
    (hs : ∀ F : ℝ → ℝ, (∑ i, (F (s.b i) - F (s.a i))) =
      (∑ i, (F (B i) - F (A i))) + (F c - F a))
    (ht : ∀ F : ℝ → ℝ, (∑ i, (F (t.b i) - F (t.a i))) =
      (∑ i, (F (B i) - F (A i))) + (F b - F a) + (F c - F b)) :
    s.r = t.r ∧ interaction802 s = interaction802 t := by
  apply signed819 s t
  intro F
  rw [hs,ht]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reflect819
#print axioms Erdos366.Skeleton.Neutral.sign819
#print axioms Erdos366.Skeleton.Neutral.signed819
#print axioms Erdos366.Skeleton.Neutral.split819
