import SK1524End
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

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


open Erdos366.BatchGate
open scoped nonZeroDivisors NumberField
set_option maxHeartbeats 600000
omit [IsGalois ℚ E]
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]

theorem descend1806 (i : E →+* F) {p : ℕ} (split : Split F p) :
    Split E p ∧ ∀ (v : FinPlace E), v.resPrime.val = p →
      ∀ w : FinPlace F, w.comap i = v → w.relE i = 1 ∧ w.relF i = 1 := by
  have pair (v : FinPlace E) (hv : v.resPrime.val = p)
      (w : FinPlace F) (hw : w.comap i = v) :
      (v.e = 1 ∧ v.f = 1) ∧ w.relE i = 1 ∧ w.relF i = 1 := by
    obtain ⟨he,hf⟩ := split w (by rw [← FinPlace.resPrime_comap i w,hw]; exact hv)
    rw [FinPlace.e_eq hw] at he
    rw [FinPlace.f_eq hw] at hf
    have halves {m n : ℕ} (h : m*n = 1) : m = 1 ∧ n = 1 := by
      have a := Nat.eq_one_of_mul_eq_one_left h
      have b := Nat.eq_one_of_mul_eq_one_right h
      exact ⟨by assumption,by assumption⟩
    exact ⟨⟨(halves he).1,(halves hf).1⟩,(halves he).2,(halves hf).2⟩
  refine ⟨?_,fun v hv w hw => (pair v hv w hw).2⟩
  intro v hv
  obtain ⟨w,hw⟩ := FinPlace.comap_surjective i v
  exact (pair v hv w hw).1

def trivialImage1806 [Algebra E H] (art : ClassGroup (𝓞 E) ≃* Gal(H/E)) : Prop :=
  ∀ v : FinPlace E, (∀ w : FinPlace H, w.comap (algebraMap E H) = v →
    w.relE (algebraMap E H) = 1 ∧ w.relF (algebraMap E H) = 1) →
    art (ClassGroup.mk0 ⟨v.asIdeal,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) = 1

theorem transfer1806 [Algebra E H] (j : H →+* F)
    (art : ClassGroup (𝓞 E) ≃* Gal(H/E)) (identity : trivialImage1806 art)
    {p : ℕ} (split : Split F p) :
    Split E p ∧ ∀ v : FinPlace E, v.resPrime.val = p → v.asIdeal.IsPrincipal := by
  obtain ⟨ground,rel⟩ := descend1806 (algebraMap E H) (descend1806 j split).1
  refine ⟨ground,?_⟩
  intro v hv
  apply (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero v.ne_bot)).mp
  apply art.injective
  rw [map_one]
  exact identity v (rel v hv)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.descend1806
#print axioms Erdos366.Skeleton.Neutral.trivialImage1806
#print axioms Erdos366.Skeleton.Neutral.transfer1806
