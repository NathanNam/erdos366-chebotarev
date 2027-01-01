import SK294End
import N57Family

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
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

theorem rotate651 (c : ℂ) (hc : ‖c‖ = 1) : Moments (fun j => c * fourth j) 0 := by
  constructor
  · intro j
    rw [norm_mul,hc,fourth_moments.unit,one_mul]
  · rw [mean_scale,fourth_moments.first]
    simp
  · have he (j : Fin 4) : c * fourth j * (c * fourth j) =
        (c*c) * (fourth j * fourth j) := by ring
    simp only [he]
    rw [mean_scale,fourth_moments.second]
    simp

variable {α : Type} [DecidableEq α] [Fintype α]

theorem sample651 (i : α) (g : (α → Fin 4) → ℂ) :
    mean g = mean (fun a => mean (fun j => g (Function.update a i j))) := by
  exact (resample i g).trans (mean_swap (fun j a => g (Function.update a i j)))

theorem twist651 {F : (α → ℂ) → ℂ} (hf : Separate F)
    (u : α → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    mean (fun a : α → Fin 4 => F (fun i => u i * fourth (a i))) = prodMean fourth F := by
  let Y (s : Finset α) (a : α → Fin 4) (i : α) :=
    if i ∈ s then u i * fourth (a i) else fourth (a i)
  have hh (s : Finset α) : mean (fun a => F (Y s a)) = prodMean fourth F := by
    induction s using Finset.induction_on with
    | empty =>
      have he (a) : Y ∅ a = fourth ∘ a := by funext i; simp [Y]
      simp only [he,prodMean]
    | @insert i s hi ih =>
      rw [← ih,sample651 i (fun a => F (Y (insert i s) a)),sample651 i (fun a => F (Y s a))]
      apply congrArg mean
      funext a
      have h₀ (j) : Y s (Function.update a i j) = Function.update (Y s a) i (fourth j) := by
        funext t
        by_cases ht : t = i
        · subst t; simp [Y,hi]
        · simp [Y,ht]
      have h₁ (j) : Y (insert i s) (Function.update a i j) =
          Function.update (Y s a) i (u i * fourth j) := by
        funext t
        by_cases ht : t = i
        · subst t; simp [Y]
        · simp [Y,ht]
      simp only [h₁,h₀]
      simpa only [Matches,Complex.ofReal_zero,sub_zero,one_mul,zero_mul,add_zero] using
        six_moments (rotate651 (u i) (hu i)) (hf i (Y s a))
  simpa only [Y,Finset.mem_univ,ite_true] using hh Finset.univ


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rotate651
#print axioms Erdos366.Skeleton.Neutral.sample651
#print axioms Erdos366.Skeleton.Neutral.twist651
