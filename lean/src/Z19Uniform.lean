import Z19Ceiling
import S14Choose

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
open Erdos366.Bands

/-- Spectral 8002–8016. Choose n before the precision. One d can be used
as the common root k as well as the base frame root, even when some
shifts are negative. The choice is uniform for every energy below X. -/
theorem uniform_frame (q : Nat.Primes) (X : ℝ) (J : ℕ) (S : Finset ℤ) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ r ∈ S, ∀ x : ℝ, x ≤ X →
        (q.val:ℝ)^r * x ≤ (n:ℝ)*Real.log q.val) ∧
      ∀ L : ℕ, J+n-1 ≤ L → ∃ d : ℕ, L < d ∧
        X ≤ ceiling q L d ∧ (n:ℝ) ≤ (q.val:ℝ)^(d-L) ∧
        (∀ r ∈ S, (L:ℤ) < (d:ℤ)+r) := by
  let T := insert (0:ℤ) S
  have ht : T.Nonempty := Finset.insert_nonempty _ _
  have hp := prime_gt q
  have hl := Real.log_pos hp
  let f := fun r : ℤ => (q.val:ℝ)^r * X
  obtain ⟨m,hm⟩ := exists_nat_gt (T.sup' ht f / Real.log q.val)
  have hu : T.sup' ht f ≤ ((m+1:ℕ):ℝ) * Real.log q.val := by
    rw [← div_le_iff₀ hl]
    exact hm.le.trans (by push_cast; linarith)
  refine ⟨m+1,by omega,fun r hr x hx => ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      ((Finset.le_sup' f (show r ∈ T from Finset.mem_insert_of_mem hr)).trans hu)
  intro L _
  obtain ⟨d,hd,ha⟩ := choose_index q.val hp (m+1) L T
  have hz : (0:ℤ) ∈ T := Finset.mem_insert_self .. 
  obtain ⟨k,hk,_,h⟩ := ha 0 hz
  have : k = d := by omega
  subst k
  refine ⟨d,hd,?_,h,?_⟩
  · have hj : X ≤ ((m+1:ℕ):ℝ) * Real.log q.val := by
      simpa only [f,zpow_zero,one_mul] using (Finset.le_sup' f hz).trans hu
    exact hj.trans (mul_le_mul_of_nonneg_right h hl.le)
  · intro r hr
    obtain ⟨k,hk,hk',_⟩ := ha r (Finset.mem_insert_of_mem hr)
    omega

end
end Erdos366.Aligned
