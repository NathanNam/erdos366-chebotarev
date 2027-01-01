import BreakArchLabel
import EnergyWindowStable

/-! Archimedean invariance for arbitrary finite meshes supporting the same
profile. With matching base frequencies the whole energy agrees as well. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {D E : Mesh}

theorem step_labels {G : Type} {q : Profile G} (h : D.Step q) (g : G) :
    Ends.On D (fun u => (q g u : ℝ)) := by
  refine ⟨fun m hm u hu => ?_,fun u hu hn => ?_⟩
  · exact congrArg Nat.cast (h.on_cell g m hm u hu)
  · simp only [h.off_grid g u hu hn,Nat.cast_zero]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {q : Profile (K ≃ₐ[ℚ] K)}

theorem mesh_arch (hd : D.Step q) (he : E.Step q) : D.A q = E.A q := by
  unfold Mesh.A archGrid
  apply congrArg (· / (Module.finrank ℚ K : ℝ))
  refine sum_congr rfl fun φ _ => ?_
  unfold archEmbedding
  refine sum_congr rfl fun g _ => ?_
  by_cases hh : partner φ g = g
  · rw [ite_eq_left hh,ite_eq_left hh]
    unfold gridValues
    simpa only [Function.comp_def] using
      Ends.label_invariant (step_labels hd g) (step_labels he g)
        (Ends.on_zero D) (Ends.on_zero E)
  · rw [ite_eq_right hh,ite_eq_right hh]
    unfold gridValues
    simpa only [Function.comp_def] using
      Ends.label_invariant (step_labels hd g) (step_labels he g)
        (step_labels hd (partner φ g)) (step_labels he (partner φ g))

theorem mesh_contact (hd : D.Step q) (he : E.Step q) (hz : D.z 0 = E.z 0) :
    D.C q = E.C q := by
  have h₁ := fullContact_stable hd D.positive D.covers (le_max_left D.M E.M)
  have h₂ := fullContact_stable he E.positive E.covers (le_max_right D.M E.M)
  unfold Mesh.C
  rw [← h₁,hz,h₂]

theorem mesh_value (hd : D.Step q) (he : E.Step q) (hz : D.z 0 = E.z 0) :
    D.value q = E.value q := by
  rw [Mesh.value,Mesh.value,mesh_arch hd he,mesh_contact hd he hz]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms mesh_arch
#print axioms mesh_contact
#print axioms mesh_value
