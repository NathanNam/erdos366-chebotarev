import PulseBridge
import CorrLogGrid
import CorrNearGrid
import CorrCellsTable

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

theorem contribution_grid (D : Mesh) (x y z : ℕ → ℝ) :
    contribution (corr D x y) (corr D y x) (corr D z y) (corr D y z) =
      mixed D x y - mirror D z y - mirror D y z := by
  rw [contribution,(log_grid D x y).2.2.1,(log_grid D y x).2.2.1,near_grid,reflected_grid,
    mirror_swap' D y z]
  ring

variable {X Y : Profile ℕ} {a b : ℕ}

theorem table_physical (hx : TableStep M D X) (hy : TableStep M D Y)
    (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) (u : ℝ) (hu : 0 < u) :
    corr D (tableGrid D X a) (tableGrid D Y b) u = physical X Y a b u :=
  corr_table hx hy ha hb hu

theorem finite_integrable (hx : TableStep M D X) (hy : TableStep M D Y)
    (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) :
    IntegrableOn (logReg (physical X Y a b)) (Set.Ioi 0) ∧
    IntegrableOn (logRef (physical X Y a b)) (Set.Ioi 0) := by
  have h := table_physical hx hy ha hb
  rw [← reg_eq h, ← ref_eq h]
  exact ⟨(log_grid D _ _).1,(log_grid D _ _).2.1⟩

theorem table_arch (hx : TableStep M D X) (hy : TableStep M D Y) :
    tableArch M D X Y = physicalArch M X Y := by
  unfold tableArch physicalArch avg
  refine congrArg (fun x : ℝ => x / ((M:ℝ)-1)) (sum_congr rfl fun i hi => ?_)
  have hr : M-i ∈ Ico 1 M := by
    rw [mem_Ico] at hi ⊢
    omega
  exact (contribution_grid D _ _ _).symm.trans
    (contribution_congr (table_physical hx hy hi hi) (table_physical hy hx hi hi)
      (table_physical hx hy hr hi) (table_physical hy hx hi hr))

theorem mesh_independent {E : Mesh} (hx : TableStep M D X) (hy : TableStep M D Y)
    (hx' : TableStep M E X) (hy' : TableStep M E Y) :
    archPart M D X Y = archPart M E X Y := by
  rw [archPart,archPart,table_arch hx hy,table_arch hx' hy']

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms contribution_grid
#print axioms table_physical
#print axioms finite_integrable
#print axioms table_arch
#print axioms mesh_independent
