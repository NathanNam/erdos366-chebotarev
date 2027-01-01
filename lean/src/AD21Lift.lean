import AD21Rows

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable {l r : ℕ} (hL : l ≤ L)
local notation "πₗ" => Prefix.coord (Fin m) (Prefix.red E (pow_dvd_pow p hL))
local notation "Xₗ" => (Fin m → ModO E (p^l))
local notation "Xₕ" => (Fin m → ModO E (p^L))

omit [IsGalois ℚ E] in
theorem lower_row (a : Fin m → 𝓞 E) (x : Xₕ) :
    rowO E (p^l) a (πₗ x) = lower E v.resPrime hL (rowO E (p^L) a x) := by
  change (∑ j, modO (p^l) (a j) * Prefix.red E (pow_dvd_pow p hL) (x j)) =
    lower E v.resPrime hL (∑ j, modO (p^L) (a j) * x j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,lower_mod]
  obtain ⟨z,hz⟩ := modO_surjective (x j)
  rw [← hz,Prefix.red_modO,lower_mod]

theorem change_index (hκ : 0 < κ) (hf : FitsAt A q H l r) (hH : 0 ≤ H)
    (hd : L+r ≤ d) (i : β) :
    (arithmetic Z I e (g i) b (q i) l r (Cells.depth (A.active i) H)).pull (up b)
      (Rho.red Z E hL) = arithmetic Z I e (g i) b (q i) L d (Cells.depth (A.active i) H) := by
  obtain ⟨hr,J,n,hJ,hn,hl,hq,h⟩ := hf
  obtain ⟨hw,hs,he⟩ := h i H hH le_rfl
  refine Rho.compatibility Z I e (g i) b hκ hJ hn (hq i) hl hL hr (by omega)
    (A.band i) hw hs he ?_
  have he' : top v.resPrime n l r ≤ top v.resPrime n L d := by
    unfold top
    exact mul_le_mul_of_nonneg_right
      (min_le_min le_rfl (pow_le_pow_right₀ (prime_gt v.resPrime).le (by omega)))
      (Real.log_pos (prime_gt v.resPrime)).le
  exact he.mono fun _ hx hu => (hx hu).trans he'

include hL in
theorem joint_lift (hκ : 0 < κ) (hf : FitsAt A q H l r) (hH : 0 ≤ H)
    (hd : L+r ≤ d) :
    (joint Z I A e g q l r b U H a).pull (up b) (fun _ => πₗ) =
      joint Z I A e g q L d b U H a := by
  unfold joint rowRead
  induction U with
  | nil => rw [List.foldr_nil,List.foldr_nil,Probe.pull_tap]
  | cons i u ih =>
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup,ih,
      ← change_index Z I A e g q L d b H hL hκ hf hH hd i]
    exact congrArg (_ ⊔ ·) (Prefix.square (up b) πₗ _ (rowO E (p^L) (a i))
      (lower E v.resPrime hL).toAddMonoidHom _ (lower_row L hL (a i)))

end
end Erdos366.Depth
