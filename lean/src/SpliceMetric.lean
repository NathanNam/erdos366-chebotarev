import SplicePrice

/-! Use the project's actual column scaling on the full active matrix.
Keeping the raw construction unchanged fails a necessary volume test. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open GainLink GainLink.Packet
set_option maxHeartbeats 4400000
variable {K : Type} [Field K] [NumberField K] {x y c d : K} {n : ℕ}

private theorem price_exact {I : Type} [Fintype I] (τ : K →ₐ[ℚ] ℂ)
    (M : Matrix I I K) (p : I → ℝ) (h : Built (M.map τ.toRingHom)) :
    ln (normalized τ M p) = ∑ i, p i := by
  have h₁ : ‖τ M.det‖ = 1 := by
    rw [AlgHom.map_det]
    exact h.norm_det
  have hd : M.det ≠ 0 := by
    intro he
    simp [he] at h₁
  rw [scaled_log τ M p hd,h₁,Real.log_one,zero_add]

namespace Net
variable {A : System K n}
abbrev Pair (A : System K n) (g : Aut K) (k : ℕ) :=
  Active (finalOrders A.scalars n g 2) k ≃ Active (fun i => A.raw i g 2) k

def priced (x y c d : K) (A : System K n) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) (k : ℕ)
    (e : Pair A g k) :=
  normalized τ (Component.minor (atLevel (fun i => A.raw i g 2) A.X.row k) e
    (fun j => readAt x y c d g j.val))
    (fun j => tariff A.S n (archLog (g.symm x) (g.symm y) τ) j.val)

theorem log_priced (h : works x y c d A) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) (k : ℕ)
    (e : Pair A g k) :
    ln (priced x y c d A g τ k e) =
      bill A.scalars n g (archLog (g.symm x) (g.symm y) τ) k := by
  obtain ⟨D⟩ := witness h g 2 (by norm_num) τ.toRingHom
  exact price_exact τ _ _ (D.minor k e)

theorem metric_gap (h : works x y c d A) (hn : 2 ≤ n) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) :
    ∃ k, (k = 2*n ∨ k = 2*n-2) ∧ 0 < k ∧ Nonempty (Pair A g k) ∧
      ∀ e : Pair A g k, 0 < Real.log n/6 ∧
        Real.log n/6 ≤ |ln (priced x y c d A g τ k e)| ∧ ¬ Built (priced x y c d A g τ k e) := by
  obtain ⟨hp,hmax⟩ := price_gap A.scalars g (archLog (g.symm x) (g.symm y) τ) hn
  obtain ⟨k,ho,hk⟩ : ∃ k, (k = 2*n ∨ k = 2*n-2) ∧
      Real.log n/6 ≤ |bill A.scalars n g (archLog (g.symm x) (g.symm y) τ) k| := by
    rcases le_max_iff.mp hmax with h₁|h₂
    · exact ⟨_,.inl rfl,h₁⟩
    · exact ⟨_,.inr rfl,h₂⟩
  refine ⟨k,ho,by omega,(full_volume h g 2 (by norm_num) τ.toRingHom k).1,?_⟩
  intro e
  rw [← log_priced h g τ k e] at hk
  refine ⟨hp,hk,fun hb => ?_⟩
  rw [zero_log hb,abs_zero] at hk
  exact (not_le.mpr hp) hk

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.log_priced
#print axioms Net.metric_gap
