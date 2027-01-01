import U18ScalarPrior

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Global366 Global366.Jet
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type}
open MeasureTheory

theorem bracket_identity (p : Nat.Primes) : L62.bracket p 1 = 1 := by
  simpa only [map_one] using L62.bracket_reduction p 1 (prism p).T.one_mem

theorem identity_zero (p : Nat.Primes) : nu p 1 = 0 := by
  rw [nu,← L62.theta_bracket,bracket_identity,map_one,norm_one,Real.log_one,neg_zero]

omit [NumberField E] in
theorem one_corrected :
    corrected (fun _ : ι => fun _ : Fin 1 => (1 : (prism p).R E))
      (LinearEquiv.refl _ _) (fun _ => (1 : Tilt p)) = single p E ι := by
  apply LinearMap.ext
  intro c
  funext j
  change (∑ t : Fin 1, (1 : (prism p).R E) *
    (cutoff p ((prism p).R E) 1 * c t)) = c 0
  rw [Fin.sum_univ_one,cutoff,bracket_identity,map_one,one_mul,one_mul]

end
end Erdos366.Layer
