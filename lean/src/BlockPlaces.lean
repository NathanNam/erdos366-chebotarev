import BlockApprox
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-! Simultaneous diagonal scaling over the infinite places. At each
place, first approximate the positive target by rationals in that place.
Weak approximation then supplies one element of K for all places.
The actual column prices depend on the place, for each fixed label. -/
namespace Global366.SlotEnergy.Component.SymBlock
open NumberField Filter Matrix GainLink GainLink.Packet
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {I K : Type} [Field K] [NumberField K]

private theorem place_dist (τ : K →ₐ[ℚ] ℂ) (x y : K) :
    dist (τ x) (τ y) =
    dist (algebraMap K (WithAbs (InfinitePlace.mk τ.toRingHom).val) x)
      (algebraMap K (WithAbs (InfinitePlace.mk τ.toRingHom).val) y) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  rfl

theorem place_scales (p : InfinitePlace K → I → ℝ) :
    ∃ r : ℕ → I → K, (∀ l i, r l i ≠ 0) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) i,
        Tendsto (fun l => τ (r l i)) atTop
          (𝓝 (Real.exp (-p (InfinitePlace.mk τ.toRingHom) i) : ℂ)) := by
  obtain ⟨q,_,hq⟩ := rational_scales (fun z : InfinitePlace K × I => p z.1 z.2)
  let B := (v : InfinitePlace K) → WithAbs v.val
  let w (l : ℕ) (i : I) : (v : InfinitePlace K) → WithAbs v.val :=
    fun v => algebraMap K (WithAbs v.val) (q l (v,i) : K)
  have H (l : ℕ) (i : I) : ∃ b : K,
      dist (w l i) (algebraMap K B b) < 1 / ((l:ℝ)+1) :=
    (InfinitePlace.denseRange_algebraMap_pi K).exists_dist_lt (w l i) (by positivity)
  choose b hb using H
  have ht (τ : K →ₐ[ℚ] ℂ) (i : I) :
      Tendsto (fun l => τ (b l i)) atTop
        (𝓝 (Real.exp (-p (InfinitePlace.mk τ.toRingHom) i) : ℂ)) := by
    let v := InfinitePlace.mk τ.toRingHom
    have hq' : Tendsto (fun l => τ (q l (v,i) : K)) atTop
        (𝓝 (Real.exp (-p v i) : ℂ)) := by
      simp only [map_ratCast]
      exact (Complex.continuous_ofReal.tendsto _).comp (hq (v,i))
    apply hq'.congr_dist
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) ?_
    intro l
    dsimp only
    rw [place_dist]
    exact (dist_le_pi_dist (w l i) (algebraMap K B (b l i)) v).trans (hb l i).le
  refine ⟨fun l i => if b l i = 0 then 1 else b l i, ?_,?_⟩
  · intro l i
    dsimp only
    split
    · exact one_ne_zero
    · assumption
  intro τ i
  apply (ht τ i).congr'
  have hn : (Real.exp (-p (InfinitePlace.mk τ.toRingHom) i) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  filter_upwards [(ht τ i).eventually (isOpen_ne.mem_nhds hn)] with l hl
  have hne : b l i ≠ 0 := by
    intro he
    exact hl (by rw [he,map_zero])
  rw [ite_eq_right hne]

theorem approx_places [Fintype I] [DecidableEq I] (M H : Matrix I I K)
    (p : InfinitePlace K → I → ℝ) :
    ∃ r : ℕ → I → K, (∀ l i, r l i ≠ 0) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) i j,
        Tendsto (fun l => τ ((M * (Matrix.diagonal (r l) * H)) i j)) atTop
          (𝓝 (((M.map τ) * (Matrix.diagonal
            (fun u => (Real.exp (-p (InfinitePlace.mk τ.toRingHom) u) : ℂ)) *
              (H.map τ))) i j)) := by
  obtain ⟨r,hr,ht⟩ := place_scales p
  exact ⟨r,hr,fun τ => limit_scaled_rows M H τ (ht τ)⟩

def placeLog (x y : K) (v : InfinitePlace K) :=
  Real.log (Real.sqrt ((v x ^ 2 + v y ^ 2 + v (x+y) ^ 2) / Real.sqrt 3))

theorem placeLog_eq (x y : K) (τ : K →ₐ[ℚ] ℂ) :
    placeLog x y (InfinitePlace.mk τ.toRingHom) = archLog x y τ := by
  unfold placeLog archLog
  rw [← map_add]
  rfl

theorem archLog_eq (x y : K) {τ ρ : K →ₐ[ℚ] ℂ}
    (h : InfinitePlace.mk τ.toRingHom = InfinitePlace.mk ρ.toRingHom) :
    archLog x y τ = archLog x y ρ := by
  rw [← placeLog_eq,← placeLog_eq,h]

variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
    {n : ℕ} {x y : K}

theorem approx_price (D : Inputs x y P S L n) (g : Aut K)
    [DecidableEq (Coord n S)] (M H : Matrix (Coord n S) (Coord n S) K) :
    ∃ r : ℕ → Coord n S → K, (∀ l i, r l i ≠ 0) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) i j,
        Tendsto (fun l => τ ((M * (Matrix.diagonal (r l) * H)) i j)) atTop
          (𝓝 (((M.map τ) * (Matrix.diagonal
            (fun u => (Real.exp (-D.colPrice g τ u) : ℂ)) * (H.map τ))) i j)) := by
  let p : InfinitePlace K → Coord n S → ℝ := fun v =>
    Sum.elim (fun i => gs n (placeLog (g.symm x) (g.symm y) v) i.val) (fun _ => 0)
  simpa only [p,placeLog_eq,Inputs.colPrice] using approx_places M H p

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms place_scales
#print axioms approx_places
#print axioms archLog_eq
#print axioms approx_price
