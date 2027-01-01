import E57Support
import Mathlib.Algebra.MvPolynomial.Rename
import N57Disk

namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open MvPolynomial Erdos366.Noise
variable {ι τ n R : Type} [CommRing R]

variable (i : ι ↪ τ) {e : n → ι} {l : n → ℝ} {k j : n} {P : MvPolynomial ι R}

/-- Inclusion of the current and later edges into the full variable
set cannot introduce any variable outside the chosen suffix. -/
theorem rename_outside (P : MvPolynomial ι R) (a : τ) (ha : a ∉ Set.range i) :
    Fits (fun m => m a = 0) (rename i P) := by
  classical
  intro m hm
  rw [support_rename_of_injective i.injective] at hm
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
  rw [← Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.embDomain_of_notMem_range i u a ha

theorem fits_rename_trans (h : Fits (Trans e l k j) P) :
    Fits (Trans (i ∘ e) l k j) (rename i P) := by
  classical
  intro m hm
  rw [support_rename_of_injective i.injective] at hm
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
  rcases h u hu with ⟨r,hk,hj,hd,rfl⟩ | ⟨r,t,hk,hj,ht⟩
  · exact Or.inl ⟨r,hk,hj,hd,Finsupp.mapDomain_single⟩
  have h' := Finsupp.mapDomain_mono (f := (i : ι → τ)) ht
  rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.mapDomain_single] at h'
  exact Or.inr ⟨r,t,hk,hj,h'⟩

theorem fits_rename_local (h : Fits (Local e l k) P) :
    Fits (Local (i ∘ e) l k) (rename i P) := by
  classical
  intro m hm
  rw [support_rename_of_injective i.injective] at hm
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨r,hk,ht⟩ := h u hu
  have h' := Finsupp.mapDomain_mono (f := (i : ι → τ)) ht
  rw [Finsupp.mapDomain_single] at h'
  exact ⟨r,hk,h'⟩

variable (ρ : τ → ℝ)

def pullDisk (z : ↥(disk ρ)) : ↥(disk (ρ ∘ i)) :=
  ⟨z.val ∘ i, fun a _ => z.property (i a) (Set.mem_univ _)⟩

theorem rename_bound {σ : R →+* ℂ} {f : ↥(disk (ρ ∘ i)) → ℂ} {ε : ℝ}
    (h : ∀ z : ↥(disk (ρ ∘ i)), ‖eval₂ σ z.val P - f z‖ < ε) :
    ∀ z : ↥(disk ρ), ‖eval₂ σ z.val (rename i P) - f (pullDisk i ρ z)‖ < ε := by
  intro z
  rw [eval₂_rename]
  exact h (pullDisk i ρ z)

end
end Erdos366.Edge
