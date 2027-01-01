import N64AlgKernel

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {z : Tilt p} {n : ℕ} {ι : Type} [Fintype ι]
variable {U V : Submodule (Trunc p z n) (ι → (Trunc p z n))}

variable {κ : Type} [Fintype κ]

theorem fg_preimage (hz : z ≠ 0) (hu : U.FG)
    (f : (κ → Trunc p z n) →ₗ[(Trunc p z n)] (ι → Trunc p z n)) :
    (U.comap f).FG := graph_fg hz hu f

/-- The source and target colengths used in the pull identity of 6.4. -/
theorem length_preimage (hz : z ≠ 0) (hu : U.FG)
    (f : (κ → Trunc p z n) →ₗ[(Trunc p z n)] (ι → Trunc p z n)) :
    dlength p z n ((ι → Trunc p z n) ⧸ U) =
    dlength p z n ((κ → Trunc p z n) ⧸ U.comap f) +
    dlength p z n ((ι → Trunc p z n) ⧸ (U ⊔ LinearMap.range f)) := by
  have hfg := fg_preimage hz hu f
  have := (coherent_power p z n κ hz).2 _ hfg
  have h := graph_length hz hu f (U.comap f).subtype
    (U.comap f).injective_subtype (Submodule.range_subtype _)
  rw [free_length p z n κ hz] at h
  linarith only [h, length_split hz hu, length_split hz hfg,
    length_split hz (hu.sup (Submodule.fg_range f))]

theorem fg_meet (hz : z ≠ 0) (hu : U.FG) (hv : V.FG) : (U ⊓ V : Submodule _ _).FG := by
  have := (coherent_power p z n ι hz).2 V hv
  have hg := (graph_fg hz hu V.subtype).map V.subtype
  rwa [Submodule.map_comap_eq,Submodule.range_subtype,inf_comm] at hg

/-- The sum and intersection colength law for finitely generated submodules. -/
theorem length_lattice (hz : z ≠ 0) (hu : U.FG) (hv : V.FG) :
    dlength p z n ((ι → Trunc p z n) ⧸ U) +
      dlength p z n ((ι → Trunc p z n) ⧸ V) =
    dlength p z n ((ι → Trunc p z n) ⧸ (U ⊔ V)) +
      dlength p z n ((ι → Trunc p z n) ⧸ (U ⊓ V)) := by
  have ht := fg_meet hz hu hv
  have := (coherent_power p z n ι hz).2 V hv
  have := (coherent_power p z n ι hz).2 _ ht
  let i : ↥(U ⊓ V : Submodule _ _) →ₗ[(Trunc p z n)] V :=
    Submodule.inclusion inf_le_right
  have hi : Function.Injective i := Submodule.inclusion_injective _
  have e : LinearMap.range i = U.comap V.subtype := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact w.property.1
    · intro h
      exact ⟨⟨x.val,h,x.property⟩,rfl⟩
  have h := graph_length hz hu V.subtype i hi e
  rw [Submodule.range_subtype] at h
  linarith only [h, length_split hz hu, length_split hz hv, length_split hz ht,
    length_split hz (hu.sup hv)]

end
end Erdos366.Drop
