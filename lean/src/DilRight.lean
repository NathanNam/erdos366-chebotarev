import DilCell
import DilGrid
import DilSeries
import DilPulse

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M] {z : ℂ}
variable (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))

def rightProduct (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop) (z : ℂ) :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  (-(logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) z) *
    (mellin (gridCoeff χ s) (-z) * reflected (pulseShift χ d) z))

include hm hl hg

omit [NeZero M] in
theorem gridJ_mellin (hr : 1 < z.re) (hu : z.re < 2) :
    HasMellin (gridJ χ d s) z
      (mellin (gridCoeff χ s) (-z) * reflected (pulseShift χ d) z) := by
  obtain ⟨C,hp⟩ := pulse_good hm hl χ d
  have hb := fun v hv => pulse_small hm χ d (v:=v) hv
  have hn : z ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  exact grid_result χ s hg (fun _ hx => cell_tail_int hp hb hx) hn (cell_mellin hp hb hr hu)

theorem gridB_mellin (hr : 1 < z.re) (hu : z.re < 2) :
    HasMellin (gridB χ d s) z (rightProduct χ d s z) :=
  series_mellin χ hr (gridJ_mellin hm hl χ d s hg hr hu)

omit [NeZero M] in
theorem gridB_cont : ContinuousOn (gridB χ d s) (Set.Ioi 0) := by
  obtain ⟨C,hp⟩ := pulse_good hm hl χ d
  have hb := fun v hv => pulse_small hm χ d (v:=v) hv
  have hi := fun x hx => cell_tail_int hp hb (x:=x) hx
  obtain ⟨K,hK⟩ := grid_bound χ s hg hi (fun _ hx => cell_tail_bound hp hb hx)
  exact series_cont χ (grid_continuous χ s hg hi (cell_tail_cont hp hb)) hK

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms rightProduct
#print axioms gridJ_mellin
#print axioms gridB_mellin
#print axioms gridB_cont
