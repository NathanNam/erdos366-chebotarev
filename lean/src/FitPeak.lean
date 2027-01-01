import FitUniform
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}


section Restricted
variable {I : Type} [Fintype I] (Q : (I → ℂ) → ℝ) (M : (I → ℂ) → Prop) (r : I → ℂ)

def readings : Set ℝ := {v | ∃ w, Q w ≤ 1 ∧ M w ∧ v = ‖∑ i, r i * w i‖}
def peak := sSup (readings Q M r)

theorem transfer_peak (Q' : (I → ℂ) → ℝ) (a : ℝ) (ha : 0 < a)
    (hm : ∀ c : ℂ, ∀ w, M w → M (c • w))
    (h : ∀ w, Q w ≤ 1 → Q' ((a:ℂ) • w) ≤ 1)
    (ne : (readings Q M r).Nonempty) (bdd : BddAbove (readings Q' M r)) :
    BddAbove (readings Q M r) ∧ a * peak Q M r ≤ peak Q' M r := by
  have hu : ∀ v ∈ readings Q M r, v ≤ peak Q' M r / a := by
    rintro v ⟨w,hw,hw',rfl⟩
    rw [le_div_iff₀ ha, mul_comm]
    apply le_csSup bdd
    refine ⟨(a:ℂ) • w,h w hw,hm _ _ hw',?_⟩
    have eq : (∑ i, r i * ((a:ℂ) • w) i) = (a:ℂ) * ∑ i, r i * w i := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
    rw [eq,norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_pos ha]
  exact ⟨⟨_,hu⟩,by rw [mul_comm,← le_div_iff₀ ha]; exact csSup_le ne hu⟩

end Restricted

theorem qHex_nonneg (w : Coord n S → ℂ) : 0 ≤ qHex w := by
  by_cases hw : w = 0
  · simp [hw,qHex,dualSquare,unhex_apply]
  exact (qHex_pos w hw).le

theorem peak_compare (τ : F →ₐ[ℚ] ℂ) {t : ℕ} (ht : 0 < t)
    (M : (Coord n S → ℂ) → Prop) (r : Coord n S → ℂ) (hz : M 0)
    (hm : ∀ c : ℂ, ∀ w, M w → M (c • w))
    (hp : 0 < peak qHex M r) {a : ℝ} (ha : 0 < a)
    (h : ∀ w, |qGraph d g τ t w - qHex w| ≤ (1-a^2)*qHex w) :
    (a/t) * peak qHex M r ≤ peak (graphSq d (g t) τ) M r ∧
      (a*t) * peak (graphSq d (g t) τ) M r ≤ peak qHex M r := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hg : (readings (graphSq d (g t) τ) M r).Nonempty :=
    ⟨_,0,by simp [graphSq],hz,rfl⟩
  have hh : (readings qHex M r).Nonempty :=
    ⟨_,0,by simp [qHex,dualSquare,unhex_apply],hz,rfl⟩
  have bdd : BddAbove (readings qHex M r) := by
    by_contra hn
    exact hp.ne' (Real.sSup_of_not_bddAbove hn)
  have f (w : Coord n S → ℂ) (hw : graphSq d (g t) τ w ≤ 1) :
      qHex (((a*(t:ℝ):ℝ):ℂ) • w) ≤ 1 := by
    have eq : qGraph d g τ t ((t:ℂ) • w) = graphSq d (g t) τ w := by
      simp [qGraph,ht']
    have ub := (abs_le.mp (h ((t:ℂ) • w))).1
    rw [eq] at ub
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_smul,qHex_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    linarith
  obtain ⟨bg,hg'⟩ := transfer_peak _ M r qHex (a*t) (by positivity) hm f hg bdd
  refine ⟨(transfer_peak _ M r _ (a/t) (by positivity) hm ?_ hh bg).2,hg'⟩
  intro w hw
  have eq : (((a / (t:ℝ):ℝ):ℂ) • w) = fun j => (t:ℂ)⁻¹ * ((a:ℂ) • w) j := by
    rw [Complex.ofReal_div,Complex.ofReal_natCast]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [eq]
  change qGraph d g τ t ((a:ℂ) • w) ≤ 1
  rw [qGraph_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have ub := (abs_le.mp (h w)).2
  calc
    _ ≤ a^2 * (qHex w + (1-a^2)*qHex w) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ qHex w := by nlinarith only [mul_nonneg (sq_nonneg (1-a^2)) (qHex_nonneg w)]
    _ ≤ 1 := hw

end
end Erdos366.GraphFit
#print axioms Erdos366.GraphFit.peak_compare
