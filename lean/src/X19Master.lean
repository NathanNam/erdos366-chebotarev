import X19Expand
import X19Product

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}

variable (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] (n : ℕ)

variable {I : Sector} {m : ℕ}

/-- The expanded product of the lower masters on the integral basis
coordinates reads the product of the tensor masters. -/
theorem expand_master (P : Fin m → BProbe Z.series I (T Z n)) :
    (product (fun k : Fin m × Over.Ix E => P k.1)).pull (expand Z E n m) =
      product (fun j => multi Z E (P j)) := by
  refine BProbe.eq_semantic fun Ω y hy => ?_
  rw [BProbe.has_pull,and_iff_right hy]
  change Ω.Has (Probe.pi (fun k : Fin m × Over.Ix E => (P k.1).raw)) _ ↔
    Ω.Has (Probe.pi (fun j => (multi Z E (P j)).raw)) _
  rw [World.has_pi,World.has_pi]
  constructor
  · intro h j
    exact (has_multi Z).mpr ⟨BProbe.tap_map hy (fun _ v => v j),fun k => h (j,k)⟩
  · intro h k
    exact ((has_multi Z).mp (h k.1)).2 k.2

theorem expand_at (P : Fin m → BProbe Z.series I (T Z n)) (b : Plane) :
    (Probe.pi (fun k : Fin m × Over.Ix E => (P k.1).raw.shift b)).pull b (expand Z E n m) =
      Probe.pi (fun j => (multi Z E (P j)).raw.shift b) := by
  rw [← product_shift,← product_shift,pull_shift_zero,← BProbe.raw_pull,expand_master]

end
end Erdos366.Diagonal
