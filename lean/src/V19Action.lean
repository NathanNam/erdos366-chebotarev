import V19Reduce

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {S : Type} [CommRing S] {m : ℕ} (a b : S)

theorem kills_pair (y : Col (S ⧸ pair a b) m) : a • y = 0 ∧ b • y = 0 := by
  obtain ⟨z,rfl⟩ := drop_surj a b y
  rw [← map_smul,← map_smul,drop_zero,drop_zero]
  exact ⟨⟨z,0,by simp⟩,⟨0,z,by simp⟩⟩

/-- Descent of a change of coordinates to the quotient at this precision. -/
theorem lower_basis (F : Col S m ≃ₗ[S] Col S m) :
    ∃ B : Col (S ⧸ pair a b) m ≃ₗ[S] Col (S ⧸ pair a b) m,
      ∀ y, B (drop a b y) = drop a b (F y) := by
  obtain ⟨g,hg⟩ := descend a b ((drop a b).comp F.toLinearMap)
    (fun _ => (kills_pair a b _).1) (fun _ => (kills_pair a b _).2)
  obtain ⟨f,hf⟩ := descend a b ((drop a b).comp F.symm.toLinearMap)
    (fun _ => (kills_pair a b _).1) (fun _ => (kills_pair a b _).2)
  change ∀ y, g (drop a b y) = drop a b (F y) at hg
  change ∀ y, f (drop a b y) = drop a b (F.symm y) at hf
  refine ⟨LinearEquiv.ofLinearMap g f ?_ ?_,hg⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := drop_surj a b y
    rw [LinearMap.comp_apply,hf,hg,F.apply_symm_apply,LinearMap.id_apply]
  · apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := drop_surj a b y
    rw [LinearMap.comp_apply,hg,hf,F.symm_apply_apply,LinearMap.id_apply]

def diagonal (t : Fin m → S) :
    Col (S ⧸ pair a b) m →ₗ[S] Col (S ⧸ pair a b) m :=
  LinearMap.pi fun j => t j • LinearMap.proj j

theorem diagonal_drop (t : Fin m → S) (y : Col S m) :
    diagonal a b t (drop a b y) = drop a b (taps t y) := by
  funext j
  exact (map_smul (pair a b).mkQ (t j) (y j)).symm

theorem original_taps (t : Fin m → S) (F : Col S m ≃ₗ[S] Col S m)
    (B : Col (S ⧸ pair a b) m ≃ₗ[S] Col (S ⧸ pair a b) m)
    (hb : ∀ y, B (drop a b y) = drop a b (F y)) :
    LinearMap.range (B.toLinearMap.comp (diagonal a b t)) =
      LinearMap.range ((drop a b).comp (F.toLinearMap.comp (taps t))) := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := drop_surj a b y
    exact ⟨z,by change drop a b (F (taps t z)) = B (diagonal a b t (drop a b z))
                rw [diagonal_drop,hb]⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨drop a b z,by change B (diagonal a b t (drop a b z)) = drop a b (F (taps t z))
                         rw [diagonal_drop,hb]⟩

end
end Erdos366.FiniteImage
