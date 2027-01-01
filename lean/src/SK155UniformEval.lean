import SK155Metric

/-! Polarization at finitely many fixed columns. The stage matrices need
not converge. We only use convergence of their squared forms. -/
namespace Erdos366.Skeleton.Neutral.Polar
open scoped Classical Topology ComplexConjugate
open Filter Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6600

variable {J : Type}

private def unitCol (i : J) : J → ℂ := fun j => if i = j then 1 else 0

/-- The oriented coefficient of wᵢ times the conjugate of wⱼ. -/
private def pair (i j : J) : ((J → ℂ) → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ((f (unitCol i + unitCol j) - f (unitCol i) - f (unitCol j)) +
    Complex.I * (f (unitCol i + Complex.I • unitCol j) - f (unitCol i) - f (unitCol j))) / 2
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable [Fintype J]

private def reconstruct (w : J → ℂ) : ((J → ℂ) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, (w i * conj (w j)) • pair i j

private theorem expansion (w : J → ℂ) (f : (J → ℂ) → ℂ) :
    reconstruct w f = ∑ i, ∑ j, (w i * conj (w j)) * pair i j f := by
  simp only [reconstruct, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private def row (a : J → ℂ) (w : J → ℂ) :=
  (∑ j, a j * w j) * conj (∑ j, a j * w j)

private theorem entry (a : J → ℂ) (i j : J) : pair i j (row a) = a i * conj (a j) := by
  have unit (i : J) : (∑ k, a k * unitCol i k) = a i := by simp [unitCol]
  have mix : (∑ k, a k * (Complex.I * unitCol j k)) = Complex.I * a j := by
    simp_rw [mul_left_comm (a _) Complex.I, ← mul_sum, unit]
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, row, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, unit, mix, map_add, map_mul,
    Complex.conj_I]
  linear_combination (a j * conj (a i) - a i * conj (a j) -
    Complex.I * a j * conj (a j)) / 2 * Complex.I_sq

private theorem recover (a w : J → ℂ) : reconstruct w (row a) = row a w := by
  rw [expansion]
  simp only [entry, row, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- A finite linear combination of squared rows admits exact reconstruction. -/
theorem rebuild {I : Type} [Fintype I] (r : ℝ) (c : I → ℝ) (a : I → J → ℂ)
    (w : J → ℂ) :
    reconstruct w (fun v => ((r * ((∑ i, c i * ‖∑ j, a i j * v j‖^2) +
        ∑ j, ‖v j‖^2) : ℝ):ℂ)) =
      ((r * ((∑ i, c i * ‖∑ j, a i j * w j‖^2) + ∑ j, ‖w j‖^2) : ℝ):ℂ) := by
  have eq : (fun v : J → ℂ => ((r * ((∑ i, c i * ‖∑ j, a i j * v j‖^2) +
        ∑ j, ‖v j‖^2) : ℝ):ℂ)) =
      (r:ℂ) • ((∑ i, (c i:ℂ) • row (a i)) + ∑ j, row (unitCol j)) := by
    funext v
    have e (j : J) : (∑ k, unitCol j k * v k) = v j := by simp [unitCol]
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, row, e,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_sum]
  rw [eq]
  refine Eq.trans ?_ (congrFun eq w).symm
  simp only [map_smul, map_add, map_sum, recover, Pi.smul_apply, Pi.add_apply, Finset.sum_apply]

private theorem moving {X : Type} {l : Filter X} {f : X → (J → ℂ) → ℂ}
    {g : (J → ℂ) → ℂ} {w : X → J → ℂ} {v : J → ℂ}
    (hp : ∀ u, Tendsto (fun x => f x u) l (𝓝 (g u)))
    (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun x => reconstruct (w x) (f x)) l (𝓝 (reconstruct v g)) := by
  have hp' (i j : J) : Tendsto (fun x => pair i j (f x)) l (𝓝 (pair i j g)) := by
    exact (((hp _).sub (hp _)).sub (hp _) |>.add
      ((((hp _).sub (hp _)).sub (hp _)).const_mul Complex.I)).div_const 2
  simp only [expansion]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((tendsto_pi_nhds.mp hw i).mul (tendsto_pi_nhds.mp hw j).star).mul (hp' i j)

/-- Pointwise convergence on every fixed column gives joint convergence
at every limit column for these forms. -/
theorem joint (f : ℕ → (J → ℂ) → ℝ) (g : (J → ℂ) → ℝ)
    (hrec : ∀ k v, reconstruct v (fun u => (f k u:ℂ)) = (f k v:ℂ))
    (hp : ∀ u, Tendsto (fun k => f k u) atTop (𝓝 (g u))) (v : J → ℂ) :
    Tendsto (fun z : ℕ × (J → ℂ) => f z.1 z.2) (atTop ×ˢ 𝓝 v) (𝓝 (g v)) := by
  let F (k : ℕ) (u : J → ℂ) := (f k u:ℂ)
  let G (u : J → ℂ) := (g u:ℂ)
  have pc (u : J → ℂ) : Tendsto (fun k => F k u) atTop (𝓝 (G u)) := (hp u).ofReal
  have eq : reconstruct v G = G v := by
    have h := moving (f := F) pc (tendsto_const_nhds (x := v))
    apply tendsto_nhds_unique _ (pc v)
    exact h.congr' (Eventually.of_forall fun k => hrec k v)
  have h := moving (f := fun z : ℕ × (J → ℂ) => F z.1) (g := G)
    (l := atTop ×ˢ 𝓝 v) (v := v) (w := Prod.snd) (fun u => (pc u).comp tendsto_fst)
    tendsto_snd
  rw [eq] at h
  have h' : Tendsto (fun z : ℕ × (J → ℂ) => (f z.1 z.2:ℂ)) (atTop ×ˢ 𝓝 v) (𝓝 (G v)) :=
    h.congr' (Eventually.of_forall fun z => hrec z.1 z.2)
  simpa only [Function.comp_def, G, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto (G v)).comp h'

end
end Erdos366.Skeleton.Neutral.Polar
