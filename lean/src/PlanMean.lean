import PlanOne
import PlanCosine
import PlanFub

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {X Y : Profile ℕ}

theorem mean_rows (hx : Ready M X) (hy : Ready M Y) (cx : Controlled M X)
    (cy : Controlled M Y) (hc : CommonCuts M X Y) (χ : DirichletCharacter ℂ M) :
    HasRayIntegral (directMean (componentWeight χ X Y)) ((regAt χ X Y + regAt χ Y X)/2) ∧
    HasRayIntegral (reflectedMean (componentWeight χ X Y)) ((refAt χ X Y + refAt χ Y X)/2) := by
  have h := rows cx cy hc χ
  have k := rows cy cx hc.swap χ
  have d : directMean (componentWeight χ X Y) =
      fun t => (dRow χ X Y t + dRow χ Y X t)/2 := by
    funext t
    rw [direct_formula hx hy,dRow,dRow,mass_swap χ hx hy]
    ring
  have r : reflectedMean (componentWeight χ X Y) =
      fun t => (rRow χ X Y t + rRow χ Y X t)/2 := by
    funext t
    rw [reflected_formula hx hy,rRow,rRow]
    ring
  rw [d,r]
  exact ⟨h.1.mean k.1,h.2.mean k.2⟩

theorem CommonCuts.same (hc : CommonCuts M X Y) : CommonCuts M X X := by
  intro R hR
  obtain ⟨D,hD,_⟩ := hc R hR
  exact ⟨D,hD,hD⟩

theorem square_summable (hx : Ready M X) (cx : Controlled M X) (hc : CommonCuts M X X)
    (χ : DirichletCharacter ℂ M) : summableKernel (componentWeight χ X X) := by
  refine self_kernel (weight_integrable hx hx χ) ?_ (mean_rows hx hx cx cx hc χ).1.1
  intro ξ
  rw [weight_diag]
  positivity

theorem weight_summable (hx : Ready M X) (hy : Ready M Y) (cx : Controlled M X)
    (cy : Controlled M Y) (hc : CommonCuts M X Y) (χ : DirichletCharacter ℂ M) :
    summableKernel (componentWeight χ X Y) :=
  cross_kernel (weight_integrable hx hy χ) (square_summable hx cx hc.same χ)
    (square_summable hy cy hc.swap.same χ) (weight_bound χ X Y)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms mean_rows
#print axioms CommonCuts.same
#print axioms square_summable
#print axioms weight_summable
