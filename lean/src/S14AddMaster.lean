import R68Observation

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
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)


theorem ceiling_end (q : Nat.Primes) (n m : ℕ) :
    ceiling q n m ∈ Icc 0 (ceiling q n m) :=
  ⟨mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.log_pos (prime_gt q)).le,le_rfl⟩

/-- Put every aligned master below the same ceiling master, replacing
heights only on null sets. No finiteness of the index types is needed. -/
theorem cover_family {α β : Type*} (E : Type) [Field E] [NumberField E]
    (B : Frame Z (l+1) m b) (I : Sector) (S : Finset α) (T' : α → Finset β)
    (f : α → β → ℝ → ℝ) (hf : ∀ i ∈ S, ∀ j ∈ T' i, Window 0 (f i j))
    (hs : ∀ i ∈ S, ∀ j ∈ T' i, ∀ᵐ r ∂logHaar, r ∉ b → f i j r = 0)
    (he : ∀ i ∈ S, ∀ j ∈ T' i, ∀ᵐ r ∂logHaar, r ∈ b → r * f i j r ≤ ceiling v.resPrime (l+1) m) :
    ∃ P : α → β → BProbe Z.series I (fun i => Over E (T Z (l+1) i)),
      ∀ i ∈ S, ∀ j ∈ T' i, P i j ≤ multi Z E (block B I (ceiling_end _ _ _)) ∧
      unshifted Z E (l+1) m I (f i j) = (P i j).raw := by
  classical
  have ex (i : α) (j : β) :
      ∃ P : BProbe Z.series I (fun i => Over E (T Z (l+1) i)),
        i ∈ S → j ∈ T' i → P ≤ multi Z E (block B I (ceiling_end _ _ _)) ∧
          unshifted Z E (l+1) m I (f i j) = P.raw := by
    by_cases h : i ∈ S ∧ j ∈ T' i
    · obtain ⟨hi,hj⟩ := h
      have hc := ceiling_end v.resPrime (l+1) m
      obtain ⟨k,hk,hk',hfk⟩ := clipped B.band hc.1 (hf i hi j hj) (hs i hi j hj) (he i hi j hj)
      exact ⟨pack E I (fits_under B hc hk hk'),fun _ _ =>
        ⟨dominated Z E B I hc _ hk',unshifted_ae Z E _ _ I B.pos (hf i hi j hj) hk hfk⟩⟩
    · exact ⟨⊥,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  choose P hP using ex
  exact ⟨P,fun i hi j hj => hP i j hi hj⟩

end
end Erdos366.Sep
