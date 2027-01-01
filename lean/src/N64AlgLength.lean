import L62End

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {z : Tilt p} {n : ℕ} {ι : Type} [Fintype ι]
variable {U V : Submodule (Trunc p z n) (ι → (Trunc p z n))}

/-- A finite Cartesian power of the truncated Witt quotient is coherent. -/
theorem coherent_power (p : Nat.Primes) (z : Tilt p) (n : ℕ) (ι : Type) [Fintype ι]
    (hz : z ≠ 0) : Coherent (Trunc p z n) (ι → Trunc p z n) := by
  exact coherent_over (prism p) (sum_refined (prism p) (fun _ : ι => Trunc p z n)
    (fun _ => n * ord p ((prism p).θ (bracket p z)))
    (fun _ => cut_refined p _ (bracket_mem p z) (bracket_ne_zero p hz) n))

theorem free_length (p : Nat.Primes) (z : Tilt p) (n : ℕ) (ι : Type) [Fintype ι]
    (hz : z ≠ 0) :
    dlength p z n (ι → Trunc p z n) = (Fintype.card ι : ℝ) * (n * nu p z) := by
  have hr := sum_refined (prism p) (fun _ : ι => Trunc p z n)
    (fun _ => n * ord p ((prism p).θ (bracket p z)))
    (fun _ => cut_refined p _ (bracket_mem p z) (bracket_ne_zero p hz) n)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hr
  change length (prism p) (ι → Trunc p z n) * Real.log p.val = _
  rw [(refined_sized _ hr).eq_length _, nu_eq, val0_bracket, mul_assoc, mul_assoc]

theorem quotient_fp (hu : U.FG) : Module.FinitePresentation (Trunc p z n) ((ι → (Trunc p z n)) ⧸ U) := by
  apply Module.finitePresentation_of_surjective U.mkQ U.mkQ_surjective
  rwa [Submodule.ker_mkQ]

theorem sub_series (hz : z ≠ 0) (hu : U.FG) :
    let _ := Module.compHom U (algebraMap (prism p).A (Trunc p z n))
    NaturalSeries p (nu p z) U (dlength p z n U) := by
  have := (coherent_power p z n ι hz).2 U hu
  exact (module_claim p z n hz U).2.2.2.2.1

theorem quot_series (hz : z ≠ 0) (hu : U.FG) :
    let _ := Module.compHom ((ι → (Trunc p z n)) ⧸ U) (algebraMap (prism p).A (Trunc p z n))
    NaturalSeries p (nu p z) ((ι → (Trunc p z n)) ⧸ U) (dlength p z n ((ι → (Trunc p z n)) ⧸ U)) := by
  have := quotient_fp hu
  exact (module_claim p z n hz ((ι → (Trunc p z n)) ⧸ U)).2.2.2.2.1

theorem length_split (hz : z ≠ 0) (hu : U.FG) :
    dlength p z n U + dlength p z n ((ι → (Trunc p z n)) ⧸ U) =
      (Fintype.card ι : ℝ) * (n * nu p z) := by
  have := (coherent_power p z n ι hz).2 U hu
  have := quotient_fp hu
  rw [← free_length p z n ι hz]
  exact (additivity p z n hz _ _ _ U.subtype U.mkQ U.injective_subtype
    (by rw [Submodule.range_subtype,Submodule.ker_mkQ]) U.mkQ_surjective).symm

end
end Erdos366.Drop
