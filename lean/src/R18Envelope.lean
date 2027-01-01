import Q18Defs

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {U : Type} {m : ℕ}

/-- Only the available nonnegative shifts need satisfy these hypotheses.
The range is allowed to have several representatives of the same value. -/
structure EnvLaw (g : U → ℝ) (W : (Fin m → U) → ℝ) (Q : ℝ) : Prop where
  nonneg : 0 ≤ Q
  dense : ∀ a b : ℝ, 0 < a → a < b → ∃ z, a < g z ∧ g z < b
  mono : ∀ u v, (∀ j, g (u j) ≤ g (v j)) → W u ≤ W v
  raise : ∀ u z, ∃ v, (∀ j, g (v j) = g z + g (u j)) ∧ W v = W u + Q * g z

def envelope (g : U → ℝ) (W : (Fin m → U) → ℝ) (Q : ℝ) (d : Fin m → ℝ) :=
  sInf {r | ∃ (u : Fin m → U) (t : ℝ), (∀ j, d j + t ≤ g (u j)) ∧ r = W u - Q * t}

namespace EnvLaw
variable {g : U → ℝ} {W : (Fin m → U) → ℝ} {Q : ℝ} (h : EnvLaw g W Q)
include h

/-- Lift both lists to available shifts on opposite sides of the desired
comparison. No division by Q occurs, including when Q = 0. -/
theorem shifted (u v : Fin m → U) (s t : ℝ)
    (hs : ∀ j, g (u j) - s ≤ g (v j) - t) :
    W u - Q * s ≤ W v - Q * t := by
  have hQ := h.nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (2 * (Q+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 2 * (Q+1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  let T := |s| + |t| + δ + 1
  obtain ⟨a,ha,ha'⟩ := h.dense (T-s-δ) (T-s)
    (by unfold T; linarith [le_abs_self s, abs_nonneg t]) (by linarith)
  obtain ⟨b,hb,hb'⟩ := h.dense (T-t) (T-t+δ)
    (by unfold T; linarith [le_abs_self t, abs_nonneg s]) (by linarith)
  obtain ⟨x,hx,hx'⟩ := h.raise u a
  obtain ⟨y,hy,hy'⟩ := h.raise v b
  have hxy : W x ≤ W y := by
    apply h.mono
    intro j
    rw [hx,hy]
    linarith only [ha',hb,hs j]
  have hcost := mul_le_mul_of_nonneg_left (show g b - g a + t - s ≤ 2 * δ by
    linarith only [ha,hb']) hQ
  linarith only [hxy,hx',hy',hcost,he,hδ]

theorem inhabited (d : Fin m → ℝ) :
    {r | ∃ (u : Fin m → U) (t : ℝ), (∀ j, d j + t ≤ g (u j)) ∧ r = W u - Q * t}.Nonempty := by
  obtain ⟨z,_⟩ := h.dense 1 2 (by norm_num) (by norm_num)
  refine ⟨_,fun _ => z,g z - ‖d‖,fun j => ?_,rfl⟩
  have hj := norm_le_pi_norm d j
  rw [Real.norm_eq_abs] at hj
  linarith only [hj,le_abs_self (d j)]

theorem bounded (d : Fin m → ℝ) :
    BddBelow {r | ∃ (u : Fin m → U) (t : ℝ), (∀ j, d j + t ≤ g (u j)) ∧ r = W u - Q * t} := by
  obtain ⟨z,_⟩ := h.dense 1 2 (by norm_num) (by norm_num)
  refine ⟨W (fun _ => z) - Q * (g z + ‖d‖),?_⟩
  rintro _ ⟨v,t,hv,rfl⟩
  apply h.shifted
  intro j
  have hj := norm_le_pi_norm d j
  rw [Real.norm_eq_abs] at hj
  linarith only [hj,neg_le_abs (d j),hv j]

theorem upper (d : Fin m → ℝ) (u : Fin m → U) (t : ℝ)
    (hup : ∀ j, d j + t ≤ g (u j)) : envelope g W Q d ≤ W u - Q * t :=
  csInf_le (h.bounded d) ⟨u,t,hup,rfl⟩

theorem exact_at (u : Fin m → U) : envelope g W Q (fun j => g (u j)) = W u := by
  apply le_antisymm
  · simpa using h.upper (fun j => g (u j)) u 0 (fun j => by simp)
  · apply le_csInf (h.inhabited _)
    rintro _ ⟨v,t,hv,rfl⟩
    simpa using h.shifted u v 0 t (fun j => by linarith only [hv j])

/-- Compare real vectors with a uniform additive allowance. -/
theorem compare (d e : Fin m → ℝ) (t : ℝ) (he : ∀ j, d j ≤ e j + t) :
    envelope g W Q d ≤ envelope g W Q e + Q * t := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (h.inhabited e)
  rintro _ ⟨u,s,hu,rfl⟩
  have ht := h.upper d u (s - t) (fun j => by linarith only [hu j,he j])
  linarith only [ht]

theorem increasing : Monotone (envelope g W Q) := by
  intro d e he
  simpa using h.compare d e 0 (fun j => by simpa using he j)

theorem translate (d : Fin m → ℝ) (t : ℝ) :
    envelope g W Q (fun j => d j + t) = envelope g W Q d + Q * t := by
  apply le_antisymm (h.compare _ _ _ (fun _ => le_rfl))
  have hr := h.compare d (fun j => d j + t) (-t) (fun j => by simp)
  linarith only [hr]

theorem lipschitz : LipschitzWith Q.toNNReal (envelope g W Q) := by
  apply LipschitzWith.of_dist_le_mul
  intro d e
  rw [Real.dist_eq,Real.coe_toNNReal Q h.nonneg,dist_eq_norm,abs_le]
  have hn (j : Fin m) : -‖d - e‖ ≤ d j - e j ∧ d j - e j ≤ ‖d - e‖ := by
    have hj := norm_le_pi_norm (d - e) j
    rw [Real.norm_eq_abs,Pi.sub_apply] at hj
    exact abs_le.mp hj
  constructor
  · have hl := h.compare e d ‖d-e‖ (fun j => by linarith only [(hn j).1])
    linarith only [hl]
  · have hr := h.compare d e ‖d-e‖ (fun j => by linarith only [(hn j).2])
    linarith only [hr]

/-- In particular, a determinant correction independent of the taps
continues to hold for arbitrary signed real shifts. -/
theorem constant (W' : (Fin m → U) → ℝ) (C : ℝ) (hc : ∀ u, W' u = W u + C)
    (d : Fin m → ℝ) : envelope g W' Q d = envelope g W Q d + C := by
  have h' : EnvLaw g W' Q := by
    refine ⟨h.nonneg,h.dense,?_,?_⟩
    · intro u v hu
      rw [hc,hc]
      linarith only [h.mono u v hu]
    · intro u z
      obtain ⟨v,hv,hv'⟩ := h.raise u z
      refine ⟨v,hv,?_⟩
      rw [hc,hc,hv']
      ring
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_csInf (h.inhabited d)
    rintro _ ⟨u,s,hu,rfl⟩
    have hx := h'.upper d u s hu
    rw [hc] at hx
    linarith only [hx]
  · apply le_csInf (h'.inhabited d)
    rintro _ ⟨u,s,hu,rfl⟩
    rw [hc]
    linarith only [h.upper d u s hu]

/-- Uniqueness already follows from monotonicity and the common-shift
rule. No continuity hypothesis on the competitor is necessary. -/
theorem unique (A : (Fin m → ℝ) → ℝ) (ha : ∀ u, A (fun j => g (u j)) = W u)
    (hm : Monotone A) (ht : ∀ d t, A (fun j => d j + t) = A d + Q * t) :
    A = envelope g W Q := by
  funext d
  apply le_antisymm
  · apply le_csInf (h.inhabited d)
    rintro _ ⟨u,t,hu,rfl⟩
    have hh : A (fun j => d j + t) ≤ A (fun j => g (u j)) := hm hu
    rw [ht,ha] at hh
    linarith only [hh]
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hQ := h.nonneg
    let δ := ε / (Q+1)
    have hδ : 0 < δ := by unfold δ; positivity
    have he : (Q+1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    let t := ‖d‖ + 1
    have hp (j : Fin m) : 0 < d j + t := by
      have hj := norm_le_pi_norm d j
      rw [Real.norm_eq_abs] at hj
      unfold t
      linarith only [hj,neg_le_abs (d j)]
    choose u hu using fun j => h.dense (d j + t) (d j + t + δ) (hp j) (by linarith only [hδ])
    have hh : A (fun j => g (u j)) ≤ A (fun j => d j + (t + δ)) :=
      hm (fun j => by linarith only [(hu j).2])
    rw [ha,ht] at hh
    have hh' := h.upper d u t (fun j => (hu j).1.le)
    linarith only [hh,hh',he,hδ]

end EnvLaw
end
end Erdos366.Flag

