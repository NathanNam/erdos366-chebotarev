import SK1465End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (s : Spacing.Data k)

open Erdos366.Noise
variable {N : ℕ} {X I : Type} [Fintype X]

def slack1466 (M N : ℕ) (Z V : ℝ) :=
  let H : ℝ := ((N-1)/M : ℕ)
  log ((M:ℝ)*Z^2) + (1 + V + H * (sqrt (2*Z^2+H^2)+H))/Z^2 - 1

theorem sum1466 (N : ℕ) {Z : ℝ} (hz : 0 < Z) (V : ℝ) :
    (∑ j, (interaction802 (slice1457 hk hM s j) +
        (slice1457 hk hM s j).r/2 * slope1458 (((N-1)/M : ℕ):ℝ) Z V)) ≤
      interaction802 s + s.r/2 * slack1466 M N Z V := by
  rw [sum_add_distrib,← sum_mul,← Finset.sum_div,widths1457]
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have e : slack1466 M N Z V = log (M:ℝ) + slope1458 (((N-1)/M : ℕ):ℝ) Z V := by
    simp only [slack1466,slope1458,log_mul hm.ne' (pow_pos hz 2).ne']
    ring
  rw [e,mul_add,← add_assoc]
  exact add_le_add (joined1465 hk hM s) le_rfl

include hk hM in
theorem local1466 (hkN : k ≤ N) (e : Fin k → I) (f : X → ℂ) {Z : ℝ} (hz : 0 < Z) :
    ∃ l g : Fin k → ℝ, Function.Injective l ∧ Function.Injective g ∧
      (∀ i j, s.p j < s.p i → l i < l j) ∧ (∀ i j, s.q j < s.q i → g i < g j) ∧
      feasible918 e l g s.p s.q (fun x => s.x (f x))
        (interaction802 s + s.r/2 * slack1466 M N Z (rmean fun x => ‖f x‖^2)) := by
  obtain ⟨l,g,li,gi,lp,gq,w,we,wg,hL,hU,hl,hc⟩ :=
    join1460 (blocks1457 hk hM) s.p s.q e (fun x => s.x (f x))
      (slice1457 hk hM s) (counts1456 hk hM hkN).1 (fun _ => f)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      hz (fun j => (real1456 hk hM hkN j).2)
  exact ⟨l,g,li,gi,lp,gq,w,we,wg,hL,hU,hl,hc.trans
    (sum1466 hk hM s N hz (rmean fun x => ‖f x‖^2))⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slack1466
#print axioms Erdos366.Skeleton.Neutral.sum1466
#print axioms Erdos366.Skeleton.Neutral.local1466
