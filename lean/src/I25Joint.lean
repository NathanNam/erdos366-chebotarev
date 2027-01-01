import I25Coeff

/-! Prices 2.5. The maximum of shifted coefficient prices is convex
jointly in all the positions and all the weights. -/
namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem approx_convex {A ν X J : Type} [Field A] [Finite ν] [Finite X]
    {v : AbsoluteValue A ℝ} (Q : PlanePrice v) (L : Layout J X)
    (P : X → MvPolynomial ν A) (hP : P ≠ 0) (n : ℕ) :
    ConvexOn ℝ Set.univ (fun z : (J → Plane) × (ν → ℝ) =>
      approx Q (L.map z.1) P hP z.2 n) := by
  refine ⟨convex_univ, ?_⟩
  rintro x - y - a b ha hb hab
  simp only [approx, smul_eq_mul, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  unfold peak
  refine Finset.sup'_le _ _ ?_
  intro d hd
  let f (z : (J → Plane) × (ν → ℝ)) (e : ν →₀ ℕ) :=
    Q.real ((L.map z.1).pow n) (coeff (tpow P n) e) - wt e z.2
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (f x) hd) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (f y) hd) hb))
  have hc := (joint Q Flat.Cap.width_pair (L.pow n) (coeff (tpow P n) d)).2
    (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
  simp only [f, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    map_add, map_smul, smul_eq_mul, Layout.pow, Layout.map_pi] at hc ⊢
  linarith only [hc]

theorem convex_limit {E : Type} [AddCommMonoid E] [Module ℝ E]
    {f : ℕ → E → ℝ} {g : E → ℝ} (hf : ∀ n, ConvexOn ℝ Set.univ (f n))
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, ?_⟩
  rintro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto (h _) (((h x).const_mul a).add ((h y).const_mul b))
    (Eventually.of_forall (fun n => (hf n).2 hx hy ha hb hab))

end
end Erdos366.Prices.Interp
