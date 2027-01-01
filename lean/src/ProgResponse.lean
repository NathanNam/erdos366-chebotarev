import ProgColumn
import ProgDivSum
import ProgDivExc

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M b : ℕ} {D : Mesh} {v : ℝ}

/-- The finite response with the exceptional-prime correction included. -/
def H (d : Pulse M) (b : ℕ) (v : ℝ) :=
  logSegment M (residue d b) (botN d v) (topN d v) -
    Real.log (Nat.factorial (baseN d v)) +
    Real.log M / ((M:ℝ)-1) * (((topN d v/M:ℕ):ℝ) - ((botN d v/M:ℕ):ℝ))

def Hstar (d : Pulse M) (b : ℕ) (v : ℝ) :=
  (∑ n ∈ segment M (residue d b) (botN d v) (topN d v), Real.log ((n:ℝ)/M)) -
    Real.log (Nat.factorial (baseN d v)) +
    Real.log M / ((M:ℝ)-1) * ((topN d v:ℝ) - (botN d v:ℝ))

theorem full_response (hm : M.Prime) (hl : 2 < M) (h : D.z 0 = 1)
    (d : Pulse M) (hb : b ∈ Ico 1 M) (hv : 0 < v) (he : v < D.z D.N) :
    response M D (fullPulse d) b v = H d b v := by
  obtain ⟨hle,hh,ht⟩ := count_floor_bounds hl d hv
  have ha : (topN d v:ℝ) < D.z D.N :=
    ((Nat.cast_le.mpr ht).trans (Nat.floor_le hv.le)).trans_lt he
  have hb' := lt_of_le_of_lt (Nat.cast_le.mpr hle) ha
  have hh' := lt_of_le_of_lt (Nat.cast_le.mpr hh) ha
  let f := divisorCount M (residue d b) (botN d v) (topN d v)
  let g (q : ℕ) := ((baseN d v/q:ℕ):ℝ)
  have e : response M D (fullPulse d) b v = meshSum M D
      (fun q => f q - g q + (exc M (topN d v) q - exc M (botN d v) q) / ((M:ℝ)-1)) :=
    mesh_ext fun _ hq => one_column hm hl d hb hv hq
  have ef : meshSum M D f = _ := mesh_logs M h ha (residue d b) (botN d v)
  have eg : meshSum M D g = _ := mesh_factorial M h hh'
  have ea : meshSum M D (exc M (topN d v)) = _ := exception_sum hm h ha
  have eb : meshSum M D (exc M (botN d v)) = _ := exception_sum hm h hb'
  rw [e,mesh_plus _ _ (fun q => f q - g q),mesh_minus _ _ f g,mesh_over _ _
    (fun q => exc M (topN d v) q - exc M (botN d v) q),
    mesh_minus _ _ (exc M (topN d v)) (exc M (botN d v)),ef,eg,ea,eb,H]
  ring

theorem response_pulse (hm : M.Prime) (hl : 2 < M) (h : D.z 0 = 1)
    (d : Pulse M) (hb : b ∈ Ico 1 M) (hv : 0 < v) (he : v < D.z D.N) :
    response M D (pulseTable d (D.z D.N)) b v = H d b v := by
  rw [← full_response hm hl h d hb hv he]
  apply mesh_ext
  intro q hq
  have hq' := (div_le_self hv.le (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans_lt he
  have e : tableSample (pulseTable d (D.z D.N)) (v/q) = tableSample (fullPulse d) (v/q) := by
    funext a
    rw [tableSample,tableSample,full_agrees d hq']
  rw [e]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms H
#print axioms Hstar
#print axioms full_response
#print axioms response_pulse
