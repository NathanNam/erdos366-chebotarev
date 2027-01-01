import S14High

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

open Erdos366.Rho
variable {α' β' : Type*}

variable {q : ℝ} {F : β' → ℝ → ℝ} {D : Finset β'}

variable {S : Finset ℤ}

theorem recover_profile (hS : S.Nonempty) (hf : Admissible b X f)
    (hc : ∀ x ∈ b, ∃ i ∈ S, x ∈ Ico (q^i) (q^(i+1 : ℤ))) :
    f =ᵐ[logHaar] high S (fun i => piece q i f) := by
  filter_upwards [hf.2.1,logHaar_ae_pos] with x hx hx'
  rw [high,dite_eq_left hS,Finset.sup'_apply]
  have hle (i : ℤ) : piece q i f x ≤ f x := by
    unfold piece Set.indicator
    split
    · exact le_rfl
    · exact hf.1.le hx'
  refine le_antisymm ?_ (Finset.sup'_le _ _ (fun i _ => hle i))
  by_cases ht : x ∈ b
  · obtain ⟨i,hi,h⟩ := hc x ht
    exact (show f x ≤ piece q i f x by rw [piece,indicator_of_mem h]).trans
      (Finset.le_sup' (fun j => piece q j f x) hi)
  obtain ⟨i,hi⟩ := hS
  exact (show f x ≤ piece q i f x by simp [piece,Set.indicator,hx ht]).trans
    (Finset.le_sup' (fun j => piece q j f x) hi)

theorem areas (hq : 1 < q) (_hS : S.Nonempty) (hf : Admissible b X f)
    (hc : ∀ x ∈ b, ∃ i ∈ S, x ∈ Ico (q^i) (q^(i+1 : ℤ))) :
    (∫ x, f x ∂logHaar) = ∑ i ∈ S, ∫ x, slice q i f x ∂logHaar := by
  have he : f =ᵐ[logHaar] fun x => ∑ i ∈ S, piece q i f x := by
    filter_upwards [hf.2.1] with x hx
    by_cases h : x ∈ b
    · obtain ⟨i,hi,hx'⟩ := hc x h
      rw [Finset.sum_eq_single_of_mem i hi, piece, indicator_of_mem hx']
      intro j _ hji
      exact indicator_of_notMem (fun hj => hji (piece_unique hq hj hx')) _
    · simp [piece,Set.indicator,hx h]
  have hint (i : ℤ) (_ : i ∈ S) : Integrable (piece q i f) logHaar := by
    simpa using (piece_window hq i hf.1).logIntegrable
  rw [integral_congr_ae he, integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun i _ => (slice_area hq i f).symm

theorem stack_swap {ι : Type} {U : Ultrafilter ι} {A : Series U} {Y : ι → Type}
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)] (a : Plane) (hS : S.Nonempty)
    (D : Finset β') (P : β' → ℤ → Probe A I Y) :
    stack a D (fun y => stack a S (P y)) = stack a S (fun i => stack a D fun y => P y i) := by
  by_cases hD : D.Nonempty
  · simp only [stack,dite_eq_left hS,dite_eq_left hD]
    exact Finset.sup'_comm hD hS P
  simp only [stack,dite_eq_left hS,dite_eq_right hD,Finset.sup'_const]

end
end Erdos366.Sep
