import J57Base
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open MvPolynomial
variable (S : Set ι)
def cut (P : MvPolynomial ι R) : MvPolynomial ι R :=
  rename (Subtype.val : S → ι) (killCompl Subtype.val_injective P)

theorem cut_keeps {P : MvPolynomial ι R} {p : (ι →₀ ℕ) → Prop} (h : Fits p P) :
    Fits p (cut S P) :=
  fun m hm => h m (support_rename_killCompl_subset Subtype.val_injective hm)

theorem cut_out (P : MvPolynomial ι R) {j : ι} (hj : j ∉ S) :
    Fits (fun m => m j = 0) (cut S P) := by
  let i : ↥S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  exact rename_outside i _ j (by rintro ⟨a,rfl⟩; exact hj a.property)

theorem cut_eval (P : MvPolynomial ι R) (σ : R →+* ℂ) (z : ι → ℂ) :
    eval₂ σ z (cut S P) = eval₂ σ (S.indicator z) P := by
  classical
  unfold cut
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,eval₂_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,eval₂_mul,hp,eval₂_mul,eval₂_X]
    by_cases hi : i ∈ S
    · let j : S := ⟨i,hi⟩
      have h : (X i : MvPolynomial ι R) = rename Subtype.val (X j) := by rw [rename_X]
      rw [h, killCompl_rename_app,← h,eval₂_X,Set.indicator_of_mem hi]
    · simp [killCompl,hi]

theorem indicator_disk {ρ : ι → ℝ} {z : ι → ℂ} (hz : z ∈ disk ρ) :
    S.indicator z ∈ disk ρ := by
  intro i hi
  by_cases h : i ∈ S
  · rw [Set.indicator_of_mem h]
    exact hz i hi
  rw [Set.indicator_of_notMem h,Metric.mem_closedBall,dist_self]
  exact (Real.exp_pos _).le
end
end Erdos366.Chain
