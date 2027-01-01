import Z19Step

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

theorem shift_ceiling (q : Nat.Primes) (r : ℤ) {D L : ℕ}
    (hd : L < d) (hD : L < D) (he : (D:ℤ) = (d:ℤ)+r) :
    (q.val:ℝ)^r * ceiling q L d = ceiling q L D := by
  have hp : 0 < (q.val:ℝ) := by exact_mod_cast q.property.pos
  have h : ((D-L:ℕ):ℤ) = r+((d-L:ℕ):ℤ) := by omega
  unfold ceiling
  rw [← mul_assoc,← zpow_natCast,← zpow_natCast,h,zpow_add₀ hp.ne']

theorem bound_step (q : Nat.Primes) (r : ℤ) {D L : ℕ}
    (hd : L < d) (hD : L < D) (he : (D:ℤ) = (d:ℤ)+r)
    {X : ℝ} (hx : X ≤ ceiling q L d)
    (hX : (q.val:ℝ)^r * X ≤ (n:ℝ)*Real.log q.val) :
    (q.val:ℝ)^r * X ≤ Rho.top q n L D := by
  rw [top_min,← shift_ceiling q r hd hD he]
  exact le_min hX (mul_le_mul_of_nonneg_left hx (by positivity))

theorem common_top (q : Nat.Primes) {L : ℕ} (hk : (n:ℝ) ≤ (q.val:ℝ)^(k-L)) :
    Rho.top q n L k = (n:ℝ) * Real.log q.val := by
  rw [Rho.top,min_eq_left hk]

end
end Erdos366.Aligned
