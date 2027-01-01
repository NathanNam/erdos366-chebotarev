import UnfoldLimits

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

/-- The test used to recover the dyadic difference of the Chebyshev function. -/
def unitBand (_ : ℕ) (u : ℝ) : Prop := u ∈ Set.Ico (1:ℝ) 2

theorem unitBand_grid (M : ℕ) : TableStep M grid (tableBit unitBand) := by
  intro a _
  refine ⟨grid.positive,grid.increasing,?_,?_⟩
  · intro _ m _ t ht
    have lo : 1 ≤ grid.z m := by
      change 1 ≤ 1 + (m:ℝ)/4
      exact le_add_of_nonneg_right (by positivity)
    have he : t < 2 ↔ grid.z m < 2 := by
      refine ⟨ht.1.trans_lt,fun h => ht.2.trans_le ?_⟩
      change 1 + (m:ℝ)/4 < 2 at h
      have hm : m < 4 := by exact_mod_cast (show (m:ℝ) < 4 by linarith)
      change 1 + ((m+1:ℕ):ℝ)/4 ≤ 2
      linarith [show ((m+1:ℕ):ℝ) ≤ 4 by exact_mod_cast Nat.succ_le_of_lt hm]
    simp only [tableBit,unitBand,Set.mem_Ico,he,lo,lo.trans ht.1]
  · intro _ t _ ht
    have hn : t ∉ Set.Ico (1:ℝ) 2 := by
      intro h
      apply ht
      rw [show grid.z 0 = 1 by norm_num [grid],show grid.z grid.N = 192 by norm_num [grid]]
      exact ⟨h.1,h.2.trans (by norm_num)⟩
    exact ite_eq_right hn

/-- One common mesh for every member of a finite family of pulses and
for all binary tests that are already step profiles on the quarter grid. -/
theorem mesh_family {I : Type} [Fintype I] (hM : 2 < M) (d : I → Pulse M)
    {X : ℝ} (hX : 192 ≤ X) :
    ∃ D : Mesh, D.z 0 = 1 ∧ D.z D.N = X ∧
      (∀ i, TableStep M D (pulseTable (d i) X)) ∧
      ∀ Y : Profile ℕ, TableStep M grid Y → TableStep M D Y := by
  obtain ⟨D,h0,h1,hd,hg⟩ := common_mesh hX M
    (fun i : I × Fin M => fun _ : Unit => ((d i.1).a * i.2.val % M : ℕ))
    (fun i => (d i.1).l) (fun i => (d i.1).r)
    (by exact_mod_cast hM) (fun i => (d i.1).lower) (fun i => (d i.1).width)
  exact ⟨D,h0,h1,(fun i a ha => hd (i,⟨a,(mem_Ico.mp ha).2⟩)),
    (fun Y hY a ha => hg _ (hY a ha))⟩

theorem two_pulse_mesh (hM : 2 < M) (d d' : Pulse M)
    {X : ℝ} (hX : 192 ≤ X) :
    ∃ D : Mesh, D.z 0 = 1 ∧ D.z D.N = X ∧
      TableStep M D (pulseTable d X) ∧ TableStep M D (pulseTable d' X) ∧
      TableStep M D (tableBit unitBand) ∧
      ∀ Y : Profile ℕ, TableStep M grid Y → TableStep M D Y := by
  obtain ⟨D,h0,h1,hd,hg⟩ := mesh_family hM (fun b : Bool => if b then d else d') hX
  exact ⟨D,h0,h1,hd true,hd false,hg _ (unitBand_grid M),hg⟩

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms unitBand_grid
#print axioms mesh_family
#print axioms two_pulse_mesh
