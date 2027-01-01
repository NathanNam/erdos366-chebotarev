import H57LiftMono
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open MvPolynomial
variable {n : Type} [Fintype n] {R : Type} [CommRing R]
  [Algebra ℚ R]

/-- Exact agreement with the complex coefficient from the norm proof. -/
theorem hermiteR_complex (b : ℕ) (y : n → ℂ) (Z : Matrix n n ℂ) (k : n →₀ ℕ) :
    hermiteR b y Z k = hermite b y Z k := by
  simp only [hermiteR,hermite,eCoeff,truncR,eTrunc,generatorR,generator,
    linearR,linearG,map_inv₀,map_mul,map_ofNat,map_natCast]

theorem hermiteR_embedding (f : R →+* ℂ) (b : ℕ) (y : n → R)
    (Z : Matrix n n R) (k : n →₀ ℕ) :
    f (hermiteR b y Z k) = hermite b (f ∘ y) (Z.map f) k := by
  rw [hermiteR_map,hermiteR_complex]

/-- Evaluating a Hermite polynomial with polynomial inputs at a complex
point gives the very coefficient bounded by the analytic argument. -/
theorem hermiteR_eval₂ {ι : Type} (σ : R →+* ℂ) (z : ι → ℂ) (b : ℕ)
    (y : n → MvPolynomial ι R) (Z : Matrix n n (MvPolynomial ι R)) (k : n →₀ ℕ) :
    eval₂ σ z (hermiteR b y Z k) =
      hermite b (fun i => eval₂ σ z (y i)) (Z.map (eval₂ σ z)) k :=
  hermiteR_embedding (eval₂Hom σ z) b y Z k

end
end Erdos366.Hermite
