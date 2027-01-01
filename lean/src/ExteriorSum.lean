import ExteriorLine

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

open Reflection
variable [IsGalois ℚ K] {T : Slots K M} {I J : Type} [Fintype I] [Fintype J]
  {Z n z b j a : ℕ}

theorem sum_line (W : Batch T I J Z) (h : Legal W) (hk : 0 < k)
    (hX : 192 ≤ X) (hM : 385 ≤ (M:ℝ))
    (hD : ∀ A : Station K M, A.T = T → A.Supports D X)
    (hf : (fixes T).card ≤ b) (hz : Z ≤ z*n) (hn : 0 < n)
    (ha : Fintype.card I + Fintype.card J ≤ a * Module.finrank ℚ K * j * (n+1)) :
    (∑ i, line W D k X i) ≤ charge b z * a * ((j:ℝ)/M*(1+1/(n:ℝ))) * cubic K n := by
  have hc : (Fintype.card I:ℝ) + Fintype.card J ≤ a * Module.finrank ℚ K * (j:ℝ) * ((n:ℝ)+1) :=
    by exact_mod_cast ha
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < M := by exact_mod_cast T.prime.pos
  refine (sum_le_sum (s:=univ) fun i _ => line_scale W h hk hX hM hD hf hz i).trans ?_
  rw [sum_const,card_univ,Fintype.card_sum,nsmul_eq_mul,Nat.cast_add]
  refine le_trans (mul_le_mul_of_nonneg_right hc (by unfold charge; positivity)) ?_
  unfold cubic
  exact le_of_eq (by field_simp)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms sum_line
