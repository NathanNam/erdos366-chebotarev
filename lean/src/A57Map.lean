import A57Input
import A57Rows

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

variable {ι n R E K : Type} [CommRing R] [Field E] [Field K]
  (s : R →+* E) (f : E →+* K) (z : ι → K) (D : K) (e : n → ι)
  (B : Matrix n n R) (r : n → MvPolynomial ι R)
variable (Z : Matrix n n (MvPolynomial ι R)) (P : MvPolynomial ι R)
variable [Fintype n] [DecidableEq n] [Algebra ℚ E] [Algebra ℚ K]

/-- Spectral 4475–4489. Once the phase and ratio bounds hold, a single
matrix over the ring suffices for every input polynomial vector q.
Entries, including the multiplier, are evaluated before penalties. -/
theorem deformed_map {A : Subring K} {l : n → ℝ}
    (h : Basis A f z D e l) (ho : ordered l B)
    (hr : ∀ i, constantCoeff (r i) = 0) (hZ : ∀ i j, constantCoeff (Z i j) = 0)
    (hP : constantCoeff P = 0) (b : ℕ) :
    ∃ T : Matrix (n → Fin (b^2)) (n → Fin (Fintype.card n * (b^2-1)+1)) K,
      (∀ j k, T j k ∈ A) ∧ ∀ q : n → MvPolynomial (Option ι) E,
      T *ᵥ (fun k => ∏ i, inputs f z D e q i ^ (k i).val) =
        substVD f z D ∘ deform s P b (makeY s e B q r) (makeZ s Z) := by
  have hrat : ∀ a, algebraMap ℚ K a ∈ A := fun a =>
    (f.map_rat_algebraMap a) ▸ h.coeff (algebraMap ℚ E a)
  obtain ⟨T,hT,hx⟩ := integral_rows A (adjust s f z D e B) (bias s f z D r)
    hrat ((makeZ s Z).map (substVD f z D)) (makeZ_mem s f z D e Z h hZ)
    _ (multiplier_mem s f z D e P h hP) b (adjust_mem s f z D e B h ho)
    (fun i => gated s f z D e h _ (hr i))
  refine ⟨T,hT,fun q => ?_⟩
  rw [hx]
  funext j
  simp only [Function.comp_apply,deform,map_mul,map_pow,hermiteR_map,
    affine_identity s f z D e B r q h.nz]

end
end Erdos366.Affine
