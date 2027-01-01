import PlanWeight
import PlanAverage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {X Y : Profile ℕ}

def dRow (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (t : ℝ) : ℝ :=
  (Real.exp (-t) * massAt χ X Y - profileAt χ X Y t)/(1-Real.exp (-t))

def rRow (χ : DirichletCharacter ℂ M) (X Y : Profile ℕ) (t : ℝ) : ℝ :=
  profileAt χ X Y t / (1+Real.exp (-t))

def HasRayIntegral (f : ℝ → ℝ) (z : ℝ) : Prop :=
  IntegrableOn f (Set.Ioi 0) ∧ (∫ t in Set.Ioi (0:ℝ), f t) = z

theorem rows (hx : Controlled M X) (hy : Controlled M Y) (hc : CommonCuts M X Y)
    (χ : DirichletCharacter ℂ M) :
    HasRayIntegral (dRow χ X Y) (regAt χ X Y) ∧ HasRayIntegral (rRow χ X Y) (refAt χ X Y) := by
  have h := avg_integral χ (fun a b => logReg (physical X Y a b))
    (fun _ ha _ hb => (full_integrals hx hy hc ha hb).1)
  have k := avg_integral χ (fun a b => logRef (physical X Y a b))
    (fun _ ha _ hb => (full_integrals hx hy hc ha hb).2)
  have d : dRow χ X Y = fun t => charAvg χ (fun a b => logReg (physical X Y a b) t) := by
    funext t
    exact (avg_affine χ (fun a b => physical X Y a b 1)
      (fun a b => physical X Y a b (Real.exp (-t))) (Real.exp (-t)) (1-Real.exp (-t))).symm
  have r : rRow χ X Y = fun t => charAvg χ (fun a b => logRef (physical X Y a b) t) := by
    funext t
    exact (avg_div χ (fun a b => physical X Y a b (Real.exp (-t))) (1+Real.exp (-t))).symm
  rw [d,r]
  exact ⟨h,k⟩

theorem HasRayIntegral.mean {f g : ℝ → ℝ} {x y : ℝ} (hf : HasRayIntegral f x) (hg : HasRayIntegral g y) :
    HasRayIntegral (fun t => (f t + g t)/2) ((x+y)/2) := by
  refine ⟨(hf.1.integrable.add hg.1.integrable).div_const _, ?_⟩
  rw [integral_div,integral_add hf.1 hg.1,hf.2,hg.2]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms dRow
#print axioms rRow
#print axioms HasRayIntegral
#print axioms rows
#print axioms HasRayIntegral.mean
