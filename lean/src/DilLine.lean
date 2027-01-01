import DilRight
import DilGauss

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M] {z : ℂ}
variable (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))

open Complex (I)
open scoped Real

def vertical (b : ℝ) (Φ : ℂ → ℂ) (η : ℝ) :=
  (∫ t : ℝ, Complex.exp (η*((b:ℂ)+(t:ℂ)*I)^2) *
      Φ ((b:ℂ)+(t:ℂ)*I)) / ((2*π:ℝ):ℂ)

def rightLine (b : ℝ) (d : Pulse M) (s : ℕ → ℝ → Prop) (η : ℝ) :=
  (∑ ψ : DirichletCharacter ℂ M, vertical b (rightProduct ψ d s) η).re

include hm hl hg

theorem right_component {b : ℝ} (hb : 1 < b) (hu : b < 2) :
    Tendsto (vertical b (rightProduct χ d s)) (𝓝[>] 0) (𝓝 (gridB χ d s 1)) := by
  have hc := (gridB_cont hm hl χ d s hg).continuousAt (Ioi_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  have hi := (gridB_mellin hm hl χ d s hg (z:=(b:ℂ)) hb hu).1
  apply (gauss_right hc hi).congr'
  filter_upwards with η
  unfold vertical
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have hr : ((b:ℂ)+(t:ℂ)*I).re = b := by simp
  rw [(gridB_mellin hm hl χ d s hg (z:=((b:ℂ)+(t:ℂ)*I))
    (by rwa [hr]) (by rwa [hr])).2]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms vertical
#print axioms rightLine
#print axioms right_component
