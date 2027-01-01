import R18Axes
import R18Signed

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Erdos366.Flag
variable {p : Nat.Primes} {m n : ℕ}

theorem append_bounds (d x : Fin m → ℝ) (e y : Fin n → ℝ) (s t : ℝ)
    (hd : ∀ i, d i + s ≤ x i ∧ x i ≤ d i + t)
    (he : ∀ j, e j + s ≤ y j ∧ y j ≤ e j + t) :
    (fun i => Fin.append d e i + s) ≤ Fin.append x y ∧
    Fin.append x y ≤ (fun i => Fin.append d e i + t) := by
  constructor
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]; exact (hd k).1
    · simp only [Fin.append_right]; exact (he k).1
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]; exact (hd k).2
    · simp only [Fin.append_right]; exact (he k).2

/-- Approach a weak gap from inside the separated region. Raise the first
block slightly more before rounding, so even equality of the original gap
to L causes no rounding error in the hypothesis. Neither axis needs a minimum. -/
theorem boundary (L : ℝ) (A : (Fin m → ℝ) → ℝ) (B : (Fin n → ℝ) → ℝ)
    (C : (Fin (m+n) → ℝ) → ℝ) (a b : ℝ)
    (hA : Monotone A) (hB : Monotone B) (hC : Monotone C)
    (tA : ∀ (d : Fin m → ℝ) (s : ℝ), A (fun i => d i + s) = A d + a*s)
    (tB : ∀ (e : Fin n → ℝ) (s : ℝ), B (fun i => e i + s) = B e + b*s)
    (tC : ∀ (x : Fin (m+n) → ℝ) (s : ℝ), C (fun i => x i + s) = C x + (a+b)*s)
    (h : ∀ (u : Fin m → Tap p) (v : Fin n → Tap p), (∀ i, L ≤ energy p (u i)) →
      (∀ i j, L + energy p (v j) ≤ energy p (u i)) →
      C (Fin.append (fun i => energy p (u i)) (fun j => energy p (v j))) =
        A (fun i => energy p (u i)) + B (fun j => energy p (v j)))
    (d : Fin m → ℝ) (e : Fin n → ℝ) (hgap : ∀ i j, L + e j ≤ d i) :
    C (Fin.append d e) = A d + B e := by
  let s := ‖d‖ + ‖e‖ + |L| + 1
  have ds (i) : 0 < d i + s ∧ L ≤ d i + s := by
    have hd := norm_le_pi_norm d i
    rw [Real.norm_eq_abs] at hd
    unfold s
    constructor <;> linarith only [hd,neg_le_abs (d i),norm_nonneg e,abs_nonneg L,le_abs_self L]
  have es (j) : 0 < e j + s := by
    have he := norm_le_pi_norm e j
    rw [Real.norm_eq_abs] at he
    unfold s
    linarith only [he,neg_le_abs (e j),norm_nonneg d,abs_nonneg L]
  have le : |C (Fin.append d e) - (A d + B e)| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (2 * (|a+b|+1))
    have hδ : 0 < δ := by unfold δ; positivity
    have hε' : 2 * (|a+b|+1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    have hdil := mul_le_mul_of_nonneg_right (le_abs_self (a+b)) hδ.le
    have hcost : (a+b) * (2*δ) ≤ ε := by linarith only [hdil,hε',hδ]
    choose u hu using fun i => energy_dense p (d i + s + δ) (d i + s + 2*δ)
      (by linarith only [(ds i).1,hδ]) (by linarith only [hδ])
    choose v hv using fun j => energy_dense p (e j + s) (e j + s + δ)
      (es j) (by linarith only [hδ])
    let x := fun i => energy p (u i)
    let y := fun j => energy p (v j)
    have eq : C (Fin.append x y) = A x + B y :=
      h u v (fun i => by linarith only [(ds i).2,(hu i).1,hδ])
        (fun i j => by linarith only [hgap i j,(hu i).1,(hv j).2])
    have hx (i) : d i + s ≤ x i ∧ x i ≤ d i + (s + 2*δ) := by
      unfold x
      constructor <;> linarith only [(hu i).1,(hu i).2,hδ]
    have hy (j) : e j + s ≤ y j ∧ y j ≤ e j + (s + 2*δ) := by
      unfold y
      constructor <;> linarith only [(hv j).1,(hv j).2,hδ]
    obtain ⟨lo,hi⟩ := append_bounds d x e y s (s + 2*δ) hx hy
    have cl := hC lo
    have cu := hC hi
    have al : A (fun i => d i + s) ≤ A x := hA (fun i => (hx i).1)
    have au : A x ≤ A (fun i => d i + (s + 2*δ)) := hA (fun i => (hx i).2)
    have bl : B (fun i => e i + s) ≤ B y := hB (fun i => (hy i).1)
    have bu : B y ≤ B (fun i => e i + (s + 2*δ)) := hB (fun i => (hy i).2)
    rw [tC,eq] at cl cu
    rw [tA] at al au
    rw [tB] at bl bu
    apply abs_le.mpr
    exact ⟨by linarith only [al,bl,cu,hcost],by linarith only [au,bu,cl,hcost]⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)

end
end Erdos366.Split
