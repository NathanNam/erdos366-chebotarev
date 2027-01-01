import CrossMetric

/-! The actual degree-24 cover. The same threshold works for all
marks in the fixed field. One finite regular presentation per degree
and mark, with all the operator and metric assertions simultaneous. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
open Read366
variable [IsGalois ℚ K]

theorem cover_metric (e : K →ₐ[ℚ] ℂ) (hj : 1 ≤ J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
    ∀ (a : ℤ) (ζ u : K), (e ζ)^2 + e ζ + 1 = 0 → evalInt (e u) (coverPoly a) = 0 →
    ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
      (D : Inputs (1-u) (ζ-ζ^2*u) P S L n),
      D.build.Regular ∧ D.mesh = grid ∧ D.flag.c = (1+2*ζ)/3 ∧ D.flag.d = (1-ζ)/3 ∧
      (∀ τ, D.HS2 τ ≤ (coeff K J * (n:ℝ))^2) ∧
      (∑ i, R (counts D.marked i)) ≤ massCoeff K J * Module.finrank ℚ K * (n:ℝ)^2 ∧
      |metricError D.build.data (metricInfinity (1-u) (ζ-ζ^2*u) n (fun _ _ _ => 0))| <
        δ * cubic K n := by
  obtain ⟨n₀,hb⟩ := growth_threshold (massCoeff K J) (coeff K J) 1 (δ/2)
  refine ⟨n₀,fun n hn he a ζ u hz hu => ?_⟩
  have hz' : ζ^2+ζ+1=0 := by
    apply e.injective
    change e (ζ^2+ζ+1) = e 0
    rw [map_add,map_add,map_pow,map_one,map_zero]
    exact hz
  have hu' : u ≠ 0 := (map_ne_zero_iff e e.injective).mp (root_nonzero hu)
  exact metric_packet hz' hu' e.toRingHom (canonical (Aut K)) hj hδ he
    (hb n hn).1 (hb n hn).2

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms cover_metric
