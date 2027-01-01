import AB20Constants

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val

/-- The supremum includes the zero values outside the pieces.
This also assigns zero to an empty profile. -/
def losses {p' : Nat.Primes} (A : Family p' β) (q : β → ℕ) (P : ℕ) : Set ℝ :=
  insert 0 {r | ∃ i t, t ∈ A.active i ∧ r = (q i:ℝ) * valP p' P / t}

def peak {p' : Nat.Primes} (A : Family p' β) (q : β → ℕ) (P : ℕ) := sSup (losses A q P)

variable [Fintype β]
theorem losses_bounded {p' : Nat.Primes} (A : Family p' β) :
    BddAbove (losses A q P) := by
  obtain ⟨l,_,hl,_,hh⟩ := (support_band A).compactRange
  refine ⟨(∑ i, (q i:ℝ)) * valP p' P / l,?_⟩
  rintro _ (rfl|⟨i,t,ht,rfl⟩)
  · exact div_nonneg (mul_nonneg (by positivity) (valP_nonneg _ _)) hl.le
  · exact div_le_div₀ (mul_nonneg (by positivity) (valP_nonneg _ _)) (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => Nat.cast_nonneg (α := ℝ) (q i)) (Finset.mem_univ i))
      (valP_nonneg _ _)) hl
      (hh (active_sub A i ht)).1

theorem peak_iff {p' : Nat.Primes} (A : Family p' β) (D : ℝ) :
    D + peak A q P ≤ H ↔
      D ≤ H ∧ ∀ i t, t ∈ A.active i → D + (q i:ℝ) * valP p' P / t ≤ H := by
  have hc := losses_bounded q P A
  have hz : (0:ℝ) ∈ losses A q P := mem_insert _ _
  constructor
  · intro h
    exact ⟨(le_add_of_nonneg_right (le_csSup hc hz)).trans h,fun i t ht =>
      (add_le_add_right (le_csSup hc (Or.inr ⟨i,t,ht,rfl⟩)) D).trans h⟩
  · rintro ⟨h,h'⟩
    apply le_sub_iff_add_le'.mp
    refine csSup_le ⟨0,hz⟩ ?_
    rintro _ (rfl|⟨i,t,ht,rfl⟩)
    · exact sub_nonneg.mpr h
    · exact le_sub_iff_add_le'.mpr (h' i t ht)

omit [Fintype β] in
theorem peak_zero {p' : Nat.Primes} (A : Family p' β) (hz : valP p' P = 0) :
    peak A q P = 0 := by
  have hs : losses A q P = {0} := by
    ext r
    simp [losses,hz]
  rw [peak,hs,csSup_singleton]

end
end Erdos366.Scalar
