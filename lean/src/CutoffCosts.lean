import CutoffSize
import NullLimit

/-! The constants p, z and W can be chosen before n. The mesh and
cutoff threshold can depend on n, as can every convergence estimate. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K}
  {n r t m j M k : ℕ} {B C T A H η : ℝ}

def curve (p z : ℕ) (W : ℝ) := (z:ℝ)*p*W

omit [IsGalois ℚ K] in
theorem limiting_bound (K : Type) [Field K] [NumberField K] {p z : ℕ} {W : ℝ}
    (hn : 0 < n) (hp : Fintype.card P ≤ p*n) (hz : copies r ≤ z*n)
    (hw : 0 ≤ W) (w : P → ℝ) (hi : ∀ i, w i ≤ W * Module.finrank ℚ K) :
    (copies r:ℝ) * ∑ i, w i ≤ curve p z W/n * cubic K n := by
  have hs : ∑ i, w i ≤ (p:ℝ)*n * (W * Module.finrank ℚ K) := by
    refine (sum_le_sum (s:=univ) fun i _ => hi i).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have hc : (copies r : ℝ) ≤ (z:ℝ)*n := by exact_mod_cast hz
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (p:ℝ)*n * (W * Module.finrank ℚ K))).trans
  apply le_of_eq
  unfold cubic curve
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

theorem eventually_below {f : ℕ → ℝ} {b a v ε : ℝ} (h : Tendsto f atTop (𝓝 b))
    (hb : b ≤ a*v) (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ l in atTop, f l ≤ (a+ε)*v := by
  have hlt : b < (a+ε)*v := by
    rw [add_mul]
    exact hb.trans_lt (lt_add_of_pos_right _ (mul_pos he hv))
  exact (h.eventually (gt_mem_nhds hlt)).mono (fun _ hl => le_of_lt hl)

theorem row_budget {p z : ℕ} {W : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hp : Fintype.card P ≤ p*n) (hz : copies r ≤ z*n)
    (hw : 0 ≤ W) (w : P → ℝ) (hi : ∀ i, w i ≤ W * Module.finrank ℚ K)
    (D : ℕ → Inputs x y P S (Leaves r t) n)
    (s : P → Aut K → ℝ → Prop) (b : ℕ → Marks K P (Fin (2^t)))
    (hd : ∀ l, (D l).depth = depth r t) (hm : ∀ l, (D l).marked = marks s (b l))
    (h₁ : ∀ i, Tendsto (fun l => (D l).mesh.value (bit (s i))) atTop (𝓝 (w i)))
    (h₂ : ∀ i a, Tendsto (fun l => (D l).mesh.value (indicator (b l) i a)) atTop (𝓝 0))
    (h₃ : ∀ i, Tendsto (fun l =>
      (D l).mesh.value (combined r (bit (s i)) (counts (b l) i))) atTop
        (𝓝 ((copies r:ℝ)^2 * w i))) :
    ∀ᶠ l in atTop, dispersion (D l).build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (curve p z W/n + η/4) * cubic K n := by
  have hf : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact eventually_below (cost_limit D s b hd hm w h₁ h₂ h₃)
    (limiting_bound K hn hp hz hw w hi) (by unfold cubic; positivity) (by positivity)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms limiting_bound
#print axioms eventually_below
#print axioms row_budget
