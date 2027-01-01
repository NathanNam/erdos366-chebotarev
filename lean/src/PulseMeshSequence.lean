import PulseMesh

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

/-- For any prescribed real cutoffs, the two pulses and every compact
grid test can be represented simultaneously, without a rationality assumption. -/
theorem two_pulse_sequence (hM : 2 < M) (d d' : Pulse M)
    (X : ℕ → ℝ) (hX : ∀ n, 192 ≤ X n) :
    ∃ D : ℕ → Mesh, (∀ n, (D n).z 0 = 1) ∧ (∀ n, (D n).z (D n).N = X n) ∧
      (∀ n, TableStep M (D n) (pulseTable d (X n))) ∧
      (∀ n, TableStep M (D n) (pulseTable d' (X n))) ∧
      (∀ n, TableStep M (D n) (tableBit unitBand)) ∧
      ∀ Y : Profile ℕ, TableStep M grid Y → ∀ n, TableStep M (D n) Y := by
  choose D h0 h1 hd hd' hw hg using fun n => two_pulse_mesh hM d d' (hX n)
  exact ⟨D,h0,h1,hd,hd',hw,fun Y hY n => hg n Y hY⟩

def bandPulse (hM : 2 < M) : Pulse M :=
  ⟨1,by decide,by omega,1,2,le_rfl,by norm_num,by norm_num⟩

theorem bandPulse_nonempty (hM : 2 < M) :
    ∃ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop ∧
      (∀ n, 192 ≤ X n) ∧ (∀ n, (D n).z 0 = 1) ∧ (∀ n, (D n).z (D n).N = X n) ∧
      (∀ n, TableStep M (D n) (pulseTable (bandPulse hM) (X n))) ∧
      (∀ n, TableStep M (D n) (tableBit unitBand)) := by
  let X := fun n : ℕ => (n:ℝ) + 192
  have hX (n : ℕ) : 192 ≤ X n := le_add_of_nonneg_left (by positivity)
  obtain ⟨D,h0,h1,hd,_,hw,_⟩ := two_pulse_sequence hM (bandPulse hM) (bandPulse hM) X hX
  exact ⟨X,D,tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop,hX,h0,h1,hd,hw⟩

theorem bandPulse_limit (hM : 2 < M) (h : TablePairs M)
    (d : Pulse M) (X : ℕ → ℝ) (hx : Tendsto X atTop atTop) (hX : ∀ n, 192 ≤ X n) :
    ∃ D : ℕ → Mesh, (∀ n, (D n).z 0 = 1) ∧ (∀ n, (D n).z (D n).N = X n) ∧
      (∀ n, TableStep M (D n) (pulseTable d (X n))) ∧
      (∀ n, TableStep M (D n) (tableBit unitBand)) ∧
      Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (tableBit unitBand))
        atTop (𝓝 0) := by
  obtain ⟨D,h0,h1,hd,_,hw,_⟩ := two_pulse_sequence hM d d X hX
  exact ⟨D,h0,h1,hd,hw,(h X D hx hX h0 h1 d hd).2 unitBand (unitBand_grid _) hw⟩

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms two_pulse_sequence
#print axioms bandPulse_nonempty
#print axioms bandPulse_limit
