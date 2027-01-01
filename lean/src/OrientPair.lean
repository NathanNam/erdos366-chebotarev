import OrientRect
import OrientLift

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (T : Slots K M) (v : PPlace K p.val) {i j : Fin N}

/-- One label-constant input suffices, even for a ramified base field. -/
theorem rect_pair (hp : p.val ≠ M) (hij : i < j) {σ : Aut K}
    (hσ : T.label σ ≡ p.val^(j.val-i.val) [MOD M]) (x y : Aut K → ℝ)
    (hs : Sided T x ∨ Sided T y) :
    rect v i j x y = 1/(p.val:ℝ)^j.val * ∑ g, y (σ*g) * x g := by
  rcases hs with hx|hy
  · rw [rect_sym]
    unfold rect
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun h => ∑ g, edge v j i h g * x g * y h),mul_sum]
    change ∑ g, ∑ t, edge v j i (σ*g) t * x t * y (σ*g) = _
    refine sum_congr rfl fun g _ => ?_
    rw [← edge_column v hij (σ*g),mul_comm (y (σ*g)),← mul_assoc,sum_mul,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    by_cases he : fullKernel v j i (σ*g) t = 0
    · simp [edge,he]
    have hh := kernel_rule T v hp hij.le (g:=t) (h:=σ*g) (Or.inr he)
    rw [hx g t (T.cancel σ ((T.lift_iff hσ).mp hh))]
  · unfold rect
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← edge_mass v hij g,← mul_assoc,sum_mul,sum_mul]
    refine sum_congr rfl fun h _ => ?_
    by_cases he : fullKernel v i j g h = 0
    · simp [edge,he]
    have hh := kernel_rule T v hp hij.le (g:=g) (h:=h) (Or.inl he)
    rw [hy h (σ*g) ((T.lift_iff hσ).mp hh)]

theorem rect_pulse (hp : p.val ≠ M) (hij : i < j) (d : Pulse M) (X u : ℝ)
    (x : Aut K → ℝ) :
    ∃ σ : Aut K, T.label σ ≡ p.val^(j.val-i.val) [MOD M] ∧
      rect v i j x (fun h => T.wave d X h ((p.val:ℝ)^j.val*u)) =
        1/(p.val:ℝ)^j.val * ∑ g, T.wave d X (σ*g) ((p.val:ℝ)^j.val*u) * x g := by
  obtain ⟨σ,hσ⟩ := T.lift hp (j.val-i.val)
  exact ⟨σ,hσ,rect_pair T v hp hij hσ _ _ (Or.inr (T.wave_sided _ _ _))⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms rect_pair
#print axioms rect_pulse
