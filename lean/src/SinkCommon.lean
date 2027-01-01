import SinkExtension

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable (A : Station K M)

structure Supports (D : Mesh) (X : ℝ) : Prop where
  start : D.z 0 = 1
  stop : D.z D.N = X
  waves : ∀ i, D.Step (A.T.wave (A.pulse i) X)
  compact : ∀ q : Prof K, grid.Step q → D.Step q

theorem support_mesh {X : ℝ} (hX : 192 ≤ X) : ∃ D, A.Supports D X := by
  obtain ⟨D,h0,h1,h2,h3⟩ := A.T.mesh (fun i => some (A.pulse i)) hX
  exact ⟨D,h0,h1,h2,h3⟩

theorem support_seq {X : ℕ → ℝ} (hX : ∀ l, 192 ≤ X l) :
    ∃ D : ℕ → Mesh, ∀ l, A.Supports (D l) (X l) := by
  choose D hd using fun l => A.support_mesh (hX l)
  exact ⟨D,hd⟩

variable {A} {D : Mesh} {X : ℝ}

theorem Supports.extn_step (hs : A.Supports D X) (q : Port → ℕ) :
    D.Step (A.extn q X) := by
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g i hi u hu
    exact sum_congr rfl fun j _ => congrArg (q j * ·) ((hs.waves j).on_cell g i hi u hu)
  · intro g u hu hn
    exact sum_eq_zero fun j _ => by rw [(hs.waves j).off_grid g u hu hn,mul_zero]

end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.support_mesh
#print axioms Station.support_seq
#print axioms Station.Supports.extn_step
