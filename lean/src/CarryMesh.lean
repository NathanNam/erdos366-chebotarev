import CarryShift

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

variable {M : ℕ} (T : Slots K M) {P I : Type}
omit [IsGalois ℚ K] in
theorem Slots.mesh [Fintype I] (d : I → Option (Pulse M))
    {X : ℝ} (hx : 192 ≤ X) :
    ∃ H : Mesh, H.z 0 = 1 ∧ H.z H.N = X ∧ (∀ i, H.Step (T.fill (d i) X)) ∧
      ∀ q : Prof K, grid.Step q → H.Step q := by
  let p : Pulse M := ⟨1,by decide,by have := T.large; omega,1,2,le_rfl,by norm_num,by norm_num⟩
  let w := fun i => (d i).getD p
  obtain ⟨H,h0,h1,h2,h3⟩ := common_mesh hx (M:ℝ) (fun i g => (T.index (w i) g:ℝ))
    (fun i => (w i).l) (fun i => (w i).r) (by exact_mod_cast (show 2 < M by have := T.large; omega))
    (fun i => (w i).lower) (fun i => (w i).width)
  refine ⟨H,h0,h1,?_,h3⟩
  intro i
  have h := h2 i
  simp only [w] at h
  cases he : d i with
  | none => exact stepNil H
  | some v => rw [he] at h; exact h

def Slots.bits (d : P → I → Option (Pulse M)) (X : ℝ) : Marks K P I :=
  fun i j g u => T.fill (d i j) X g u = 1

omit [IsGalois ℚ K] in
theorem Slots.indicator_bits (d : P → I → Option (Pulse M)) (X : ℝ) (i : P) (j : I) :
    indicator (T.bits d X) i j = T.fill (d i j) X := by
  funext g u
  have h := T.fill_binary (d i j) X g u
  unfold indicator
  split
  · next he => exact he.symm
  · next he => unfold bits at he; omega

omit [IsGalois ℚ K] in
theorem Slots.all_steps [Fintype P] [Fintype I] (d : P → I → Option (Pulse M))
    {X : ℝ} (hx : 192 ≤ X) :
    ∃ H : Mesh, H.z 0 = 1 ∧ H.z H.N = X ∧ (∀ i j, H.Step (indicator (T.bits d X) i j)) ∧
      ∀ q : Prof K, grid.Step q → H.Step q := by
  obtain ⟨H,h0,h1,hs,hg⟩ := T.mesh (fun x : P × I => d x.1 x.2) hx
  exact ⟨H,h0,h1,fun i j => by rw [T.indicator_bits]; exact hs (i,j),hg⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Slots.mesh
#print axioms Slots.indicator_bits
#print axioms Slots.all_steps
