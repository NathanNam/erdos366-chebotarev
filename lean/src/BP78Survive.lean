import Height78

namespace Erdos366.CollisionGate
noncomputable section
open Finset NumberField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {E : Type} [Field E] [NumberField E] {p b : ℕ} [Fact p.Prime]

theorem fibre_norm (φ : 𝓞 E →+* ZMod p) :
    Ideal.absNorm (RingHom.ker φ) = p := by
  have e := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective φ)
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card p))

theorem detects (φ : 𝓞 E →+* ZMod p) (z : 𝓞 E) (hz : z ≠ 0)
    (lt : (Algebra.norm ℤ z).natAbs < p) : φ z ≠ 0 := by
  intro zero
  have d := Ideal.absNorm_dvd_norm_of_mem (RingHom.mem_ker.mpr zero)
  rw [fibre_norm,← Int.dvd_natAbs,Int.natCast_dvd_natCast] at d
  exact lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hz)) d)

theorem bound_norm (z : 𝓞 E) (r : ℝ) (h : ∀ σ : E →+* ℂ, ‖σ z‖ ≤ r) :
    ((Algebra.norm ℤ z).natAbs:ℝ) ≤ r ^ Fintype.card (E →+* ℂ) := by
  have eq : (∏ σ : E →+* ℂ, ‖σ z‖) = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (z:E))‖ := by
    rw [Algebra.norm_eq_prod_embeddings,norm_prod,
      ← Equiv.prod_comp (RingHom.equivRatAlgHom E ℂ)]
    rfl
  rw [← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast] at eq
  have t : ((Algebra.norm ℤ z).natAbs:ℝ) = |((Algebra.norm ℤ z):ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
  rw [t,← eq]
  simpa only [prod_const,card_univ] using
    (prod_le_prod₀ (s := univ) (f := fun σ : E →+* ℂ => ‖σ z‖) (g := fun _ => r)
      (fun _ _ => norm_nonneg _) (fun σ _ => h σ))

def radius (x : Fin b → 𝓞 E) (R : ℝ) :=
  ∀ (i : Fin b) (σ : E →+* ℂ), ‖σ (x i)‖ ≤ R

theorem survives (φ : 𝓞 E →+* ZMod p) {x y : Fin b → 𝓞 E} (ne : x ≠ y)
    {R : ℝ} (hx : radius x R) (hy : radius y R)
    (small : (2*R) ^ Fintype.card (E →+* ℂ) < p) : φ ∘ x ≠ φ ∘ y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have q := bound_norm (x i - y i) (2*R) fun σ => by
    simp only [map_sub]
    exact (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hx i σ) (hy i σ))
  have lt : (Algebra.norm ℤ (x i - y i)).natAbs < p := by exact_mod_cast q.trans_lt small
  intro eq
  exact detects φ _ (sub_ne_zero.mpr hi) lt (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun eq i))

end
end Erdos366.CollisionGate
