import SinkCommon

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable (A : Station K M)

theorem all_mesh (T : Slots K M) {X : ℝ} (hX : 192 ≤ X) :
    ∃ D : Mesh, D.z 0 = 1 ∧ D.z D.N = X ∧
      ∀ A : Station K M, A.T = T → A.Supports D X := by
  let ofShift (s : {a : Fin M // 0 < a.val}) : Station K M :=
    ⟨T,s.val.val,s.property,s.val.isLt⟩
  obtain ⟨D,h0,h1,h2,h3⟩ := T.mesh
    (fun z : {a : Fin M // 0 < a.val} × Port => some ((ofShift z.1).pulse z.2)) hX
  refine ⟨D,h0,h1,?_⟩
  rintro ⟨t,a,p,h⟩ he
  change t = T at he
  subst t
  exact ⟨h0,h1,fun i => h2 (⟨⟨a,h⟩,p⟩,i),h3⟩
end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.all_mesh
