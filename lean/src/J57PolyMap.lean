import J57Base

namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial Matrix

variable {ι n R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Fintype n] [DecidableEq n]

theorem act_map (f : S →+* T) (B : Triple n S) (v : n → S) (D : S)
    (s a t : n → S) :
    f ∘ act B v D s a t =
      act (B.map f) (f ∘ v) (f D) (f ∘ s) (f ∘ a) (f ∘ t) := by
  funext i
  simp only [Function.comp_apply,act,Triple.map,Pi.add_apply,Pi.smul_apply,
    mulVec_diagonal,smul_eq_mul,map_add,map_mul,map_sub,map_one,RingHom.map_mulVec]

omit [Fintype n] [DecidableEq n] in
theorem triple_eval_map (f : S →+* T) (σ : R →+* S) (z : ι → S)
    (B : Triple n (MvPolynomial ι R)) :
    (B.map (eval₂ σ z)).map f = B.map (eval₂ (f.comp σ) (f ∘ z)) := by
  change B.map (f ∘ eval₂ σ z) = _
  congr 1
  exact funext (eval₂_comp_left f σ z)

/-- Applying any ring homomorphism to the recursively computed vector
gives the recursion over the new ring with the same program. -/
theorem output_map (f : S →+* T) (σ : R →+* S) (z : ι → S) (D : S)
    (a t : ℕ → n → S) (u : n → S) (ps : Program ι n R) :
    f ∘ output σ z D a t u ps =
      output (f.comp σ) (f ∘ z) (f D) (fun j => f ∘ a j) (fun j => f ∘ t j) (f ∘ u) ps := by
  induction ps with
  | nil => rfl
  | cons step ps ih =>
    obtain ⟨e,B⟩ := step
    rw [output,output,act_map,ih,triple_eval_map]
    rfl

end
end Erdos366.Chain
