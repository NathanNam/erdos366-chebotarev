import BreakRefine

/-! A single mesh, common to all rows and labels, for finitely many
positive pairs of slopes and label-dependent shifts on [1,X). -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

variable {G I : Type}

def affineBit (U V : ℝ) (θ : G → ℝ) (X : ℝ) : Profile G := fun g u =>
  if u ∈ Set.Ico 1 X then (⌊(U+V)*u+θ g⌋ - ⌊U*u+θ g⌋ - ⌊V*u⌋).toNat else 0

def affinePoints (U V θ X : ℝ) : Finset ℝ :=
  (floorPoints (U+V) θ X ∪ floorPoints U θ X) ∪ floorPoints V 0 X

theorem step_affine {D : Mesh} {U V X : ℝ} {θ : G → ℝ}
    (h0 : D.z 0 = 1) (hX : D.z D.N = X) (hU : 0 < U) (hV : 0 < V)
    (h : ∀ g, Uncut D (affinePoints U V (θ g) X)) : D.Step (affineBit U V θ X) := by
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g m hm u hu
    have hv := cell_bounds h0 hX hm hu
    have hu' : u ∈ Set.Ico 1 X := ⟨hv.1.trans hu.1,hv.2⟩
    have hz' : D.z m ∈ Set.Ico 1 X := ⟨hv.1,hu.1.trans_lt hv.2⟩
    have h₁ := cell_floor h0 hX hm hu (add_pos hU hV) (h g).left.left
    have h₂ := cell_floor h0 hX hm hu hU (h g).left.right
    have h₃ := cell_floor h0 hX hm hu hV (h g).right
    simp only [add_zero] at h₃
    simp only [affineBit,ite_eq_left hu',ite_eq_left hz',h₁,h₂,h₃]
  · intro g u _ hu
    rw [h0,hX] at hu
    simp only [affineBit, ite_eq_right hu]

theorem affine_mesh [Fintype G] [Fintype I] {X : ℝ} (hx : 192 ≤ X)
    (U V : I → ℝ) (θ : I → G → ℝ) (hU : ∀ i, 0 < U i) (hV : ∀ i, 0 < V i) :
    ∃ D : Mesh, D.z 0 = 1 ∧ D.z D.N = X ∧
      (∀ i, D.Step (affineBit (U i) (V i) (θ i) X)) ∧
      (∀ q : Profile G, grid.Step q → D.Step q) := by
  let s := univ.biUnion (fun i : I =>
    univ.biUnion (fun g : G => affinePoints (U i) (V i) (θ i g) X))
  obtain ⟨D,h0,hX,h⟩ := mesh_of_breaks (show 1 ≤ X by linarith) (s ∪ endpoints grid)
  refine ⟨D,h0,hX,?_,?_⟩
  · intro i
    apply step_affine h0 hX (hU i) (hV i)
    intro g
    exact h.left.mono (fun _ ha => mem_biUnion.mpr
      ⟨i,mem_univ i,mem_biUnion.mpr ⟨g,mem_univ g,ha⟩⟩)
  · intro q hq
    exact refine_step h0 (by norm_num [grid]) (by rw [hX]; norm_num [grid]; exact hx) h.right hq

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms step_affine
#print axioms affine_mesh
