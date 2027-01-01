import SK303Rotate

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
open scoped BigOperators
variable (T : Family E) (D : Mesh) (i : S) (σ τ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- The rotated witness is the literal image under r. No increase of
the archimedean tolerance, change of band or new lattice is needed. -/
theorem image303 (hD : partition d D) {ρ η : ℝ} (hr : 1 < ρ) (j : ℕ)
    {r : Gal(E/ℚ)} (h : moved303 d D i σ τ r)
    (hc : ∀ v : FinPlace E, (∃ m, resonant D (ρ^j) ρ v.resPrime m) →
      ∀ a : Gal(E/ℚ), frob (a • v) = a * frob v * a⁻¹)
    (he : element249 D (port249 d D i τ) η ρ j) :
    element249 D (port249 d D i σ) η ρ j := by
  obtain ⟨z,hz,hf,ha⟩ := he
  refine ⟨r z,(map_ne_zero_iff r r.injective).mpr hz,fun w => ?_,fun e => ?_⟩
  · suffices ∀ v : FinPlace E,
        (r • v).abv (r z) ≤ ((r • v).resPrime.val:ℝ) ^
          quota249 D (port249 d D i σ) (ρ^j) ρ (r • v) by
      simpa only [smul_inv_smul] using this (r⁻¹ • w)
    intro v
    rw [quota303 d D i σ τ hr j v h (fun h' => hc v h' r), FinPlace.resPrime_smul,
      FinPlace.abv_smul, AlgEquiv.symm_apply_apply]
    exact hf v
  · rw [portTarget249 d D i σ hD,← portTarget249 d D i τ hD]
    exact ha (e.comp r.toAlgHom)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.image303
