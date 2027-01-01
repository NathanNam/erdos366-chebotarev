import N57Mean
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α : Type} [Fintype α] {v : α → ℂ} {δ : ℝ}

variable {f g : ℂ → ℂ}

/-- A one-coordinate identity of averages. -/
def Matches (v : α → ℂ) (δ : ℝ) (f : ℂ → ℂ) : Prop :=
  mean (fun a => f (v a)) =
    (1 - (δ : ℂ)) * mean (fun j => f (fourth j)) + (δ : ℂ) * f 1

theorem matches_add (hf : Matches v δ f) (hg : Matches v δ g) :
    Matches v δ (fun z => f z + g z) := by
  unfold Matches at *
  rw [mean_add,mean_add,hf,hg]
  ring

theorem matches_scale (c : ℂ) (hf : Matches v δ f) :
    Matches v δ (fun z => c * f z) := by
  unfold Matches at *
  rw [mean_scale,mean_scale,hf]
  ring

theorem matches_star (hf : Matches v δ f) :
    Matches v δ (fun z => star (f z)) := by
  unfold Matches at *
  rw [mean_star,mean_star,hf]
  simp

theorem matches_first (hv : Moments v δ) :
    Matches v δ (fun z => z) := by
  unfold Matches
  rw [hv.first,fourth_moments.first]
  simp

theorem matches_second (hv : Moments v δ) :
    Matches v δ (fun z => z * z) := by
  unfold Matches
  rw [hv.second,fourth_moments.second]
  simp

variable [Nonempty α]

theorem matches_const (c : ℂ) : Matches v δ (fun _ => c) := by
  unfold Matches
  rw [mean_const,mean_const]
  ring

theorem matches_modulus (hv : Moments v δ) :
    Matches v δ (fun z => z * star z) := by
  have he (z : ℂ) (h : ‖z‖ = 1) : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj',h,Complex.ofReal_one,one_pow]
  unfold Matches
  simp only [fun a => he _ (hv.unit a),fun j => he _ (fourth_moments.unit j),
    mean_const,star_one]
  ring

end
end Erdos366.Noise
