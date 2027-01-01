import LevelStage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open GainLink.Packet GainLink NumberField Finset Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

def scaleAt (u : ℝ) : ℝ := (Trace.cut 192 u).toNat

def units : Mesh where
  N := 191
  z := unitGrid
  M := 8
  positive := (common_arch_profile ℚ).positive
  increasing := (common_arch_profile ℚ).increasing
  covers := by norm_num [unitGrid]

theorem scale_on : Ends.On grid scaleAt := by
  constructor
  · intro m hm u hu
    rw [scaleAt,scaleAt,grid_cut m hm u hu]
  · intro u _ hu
    have hc : Trace.cut 192 u = 0 := by
      by_contra hn
      apply hu
      rw [show grid.z 0 = 1 by norm_num [grid],show grid.z grid.N = 192 by norm_num [grid]]
      exact Trace.cut_support hn
    simp [scaleAt,hc]

def tValues := scaleAt ∘ grid.z
def aValues := LevelClip.weight ∘ grid.z

theorem unit_eq : labelGrid grid.N grid.z tValues tValues = Fixed.intervalA := by
  have hh : Ends.On units scaleAt :=
    step_labels (D:=units) (q:=common ℚ) (common_arch_profile ℚ) 1
  rw [tValues,Ends.label_invariant scale_on hh scale_on hh]
  have hm : ∀ m, m < units.N → (scaleAt ∘ units.z) m = Fixed.value m :=
    common_sample (1 : Aut ℚ)
  rw [labelGrid_congr hm hm,labelGrid_common]
  exact realGrid_fixed

theorem mark_eq : labelGrid grid.N grid.z aValues aValues = Csource - Dsource := by
  rw [aValues,Ends.label_invariant LevelClip.weight_grid LevelClip.weight_bands
    LevelClip.weight_grid LevelClip.weight_bands]
  have hm : ∀ m, m < LevelClip.bands.N →
      (LevelClip.weight ∘ LevelClip.bands.z) m = markValues m :=
    mark_sample ℚ (1 : Aut ℚ)
  rw [labelGrid_congr hm hm,labelGrid_common]
  exact markGrid_eq

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
#print axioms scale_on
#print axioms unit_eq
#print axioms mark_eq
