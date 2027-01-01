import ReflectNormalize

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {N : ℕ}

def avg (M : ℕ) (x : ℕ → ℝ) := (∑ a ∈ Ico 1 M, x a) / ((M:ℝ)-1)

def sideCross (M : ℕ) (p : Nat.Primes) (i j : Fin N) (x y : ℕ → ℝ) :=
  1/(p.val:ℝ)^j.val * if p.val = M then avg M x * avg M y else
    avg M (fun a => y (p.val^(j.val-i.val) * a % M) * x a)

def sideDiag (M : ℕ) (p : Nat.Primes) (D : ℝ) (i : Fin N) (x y : ℕ → ℝ) :=
  let c := avg M (fun a => x a * y a)
  1/(p.val:ℝ)^i.val * (D*c - if p.val = M then c - avg M x * avg M y else 0)

theorem mean_sum (x : ℕ → ℝ) :
    (∑ g, x (T.label g)) = (Module.finrank ℚ K:ℝ) * avg M x := by
  have hm : (M:ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast T.prime.one_lt : (1:ℝ) < M)).ne'
  rw [side_sum T,degree_count T,avg,mul_assoc,mul_div_cancel₀ _ hm]

omit [IsGalois ℚ K] in
theorem shifted_side {σ : Aut K} {n : ℕ} (h : T.label σ ≡ n [MOD M]) (g : Aut K) :
    T.label (σ*g) = n * T.label g % M := by
  have he := (T.product σ g).trans (h.mul_right (T.label g))
  exact (Nat.mod_eq_of_lt (T.lt _)).symm.trans he

theorem cross_labels (p : Nat.Primes) (i j : Fin N) (x y : ℕ → ℝ) :
    crossForm T p i j (fun g => x (T.label g)) (fun h => y (T.label h)) =
      Module.finrank ℚ K * sideCross M p i j x y := by
  have hd : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  unfold crossForm sideCross
  by_cases h : p.val = M
  · rw [dite_eq_left h,ite_eq_left h,mean_sum T x,mean_sum T y,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
    field_simp
  · rw [dite_eq_right h,ite_eq_right h]
    simp only [shifted_side T (T.lift h (j.val-i.val)).choose_spec]
    rw [mean_sum T (fun a => y (p.val^(j.val-i.val) * a % M) * x a)]
    ring

theorem diag_labels (p : Nat.Primes) (i : Fin N) (x y : ℕ → ℝ) :
    diagForm M p i (fun g => x (T.label g)) (fun h => y (T.label h)) =
      Module.finrank ℚ K * sideDiag M p (discShare K p) i x y := by
  have hd : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [diagForm,sideDiag,mean_sum T x,mean_sum T y,mean_sum T (fun a => x a * y a),
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  split
  · field_simp
  · ring

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.mean_sum
#print axioms Reflection.shifted_side
#print axioms Reflection.cross_labels
#print axioms Reflection.diag_labels
