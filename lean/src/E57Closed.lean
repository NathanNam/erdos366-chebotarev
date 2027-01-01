import E57Support
import V57Phase
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable {D : Set (ι → ℂ)} [CompactSpace (↥D)] {σ : R →+* ℂ}
variable {p : (ι →₀ ℕ) → Prop} {f g : D → ℂ}

/-- Sup norm closure with support restrictions imposed before evaluation. -/
def Near (D : Set (ι → ℂ)) [CompactSpace (↥D)] (σ : R →+* ℂ)
    (p : (ι →₀ ℕ) → Prop) (f : D → ℂ) : Prop :=
  ∃ u : C(↥D,ℂ), u ∈ closure (evalOnDomain D σ '' {P | Fits p P}) ∧ ∀ z, u z = f z

theorem near_get (hf : Near D σ p f) {ε : ℝ} (he : 0 < ε) :
    ∃ P : MvPolynomial ι R, Fits p P ∧
      ∀ z : D, ‖MvPolynomial.eval₂ σ z.val P - f z‖ < ε := by
  obtain ⟨u,hu,heq⟩ := hf
  obtain ⟨_,⟨P,hP,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hu ε he
  refine ⟨P,hP,fun z => ?_⟩
  have hh := (ContinuousMap.dist_apply_le_dist z).trans_lt h
  rw [heq,evalOnDomain_apply,dist_comm,dist_eq_norm] at hh
  exact hh

theorem near_zero : Near D σ p (fun _ => 0) :=
  ⟨_,subset_closure ⟨0,fits_zero p,rfl⟩,by simp⟩

theorem near_add (hf : Near D σ p f) (hg : Near D σ p g) :
    Near D σ p (fun z => f z + g z) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨u + v,?_,fun z => congrArg₂ (· + ·) (eu z) (ev z)⟩
  refine map_mem_closure₂ continuous_add hu hv ?_
  rintro _ ⟨P,hP,rfl⟩ _ ⟨Q,hQ,rfl⟩
  exact ⟨P + Q,fits_add hP hQ,map_add _ _ _⟩

theorem near_sum {α : Type} (s : Finset α) {a : α → D → ℂ}
    (ha : ∀ i, Near D σ p (a i)) :
    Near D σ p (fun z => ∑ i ∈ s, a i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact near_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact near_add (ha i) ih

/-- Restore the required factors after approximation of the unrestricted part. -/
theorem near_factor {hd : DenseRange σ} (B : MvPolynomial ι R)
    (hB : ∀ P, Fits p (B * P)) (hf : Ap (polyRing D σ hd) f) :
    Near D σ p (fun z => MvPolynomial.eval₂ σ z.val B * f z) := by
  obtain ⟨u,hu,eu⟩ := hf
  let M := evalOnDomain D σ B
  change u ∈ closure ((evalOnDomain D σ).range : Set C(↥D,ℂ)) at hu
  refine ⟨M * u,?_,fun z => by simp [M,evalOnDomain_apply,eu]⟩
  have H : Continuous (fun v => M * v) := continuous_const.mul continuous_id
  refine closure_mono ?_ (image_closure_subset_closure_image H ⟨u,hu,rfl⟩)
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨P,rfl⟩ := RingHom.mem_range.mp hv
  exact ⟨_,hB P,map_mul _ _ _⟩

/-- Approximate only the scalar in an allowed linear term. -/
theorem near_coeff (hd : DenseRange σ) (j : ι) (c : ℂ)
    (hB : ∀ r : R, Fits p (MvPolynomial.C r * MvPolynomial.X j)) :
    Near D σ p (fun z => c * z.val j) := by
  let M := evalOnDomain D σ (MvPolynomial.X j)
  let F := fun a : ℂ => ContinuousMap.const (↥D) a * M
  have H : Continuous F := ContinuousMap.continuous_const'.mul continuous_const
  refine ⟨F c,?_,fun z => by simp [F,M,evalOnDomain_apply]⟩
  refine closure_mono ?_ (image_closure_subset_closure_image H ⟨c,hd c,rfl⟩)
  rintro _ ⟨_,⟨r,rfl⟩,rfl⟩
  refine ⟨_,hB r,?_⟩
  rw [map_mul]
  congr 1
  ext z
  simp [evalOnDomain_apply]
end
end Erdos366.Edge
