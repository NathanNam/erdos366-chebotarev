import SK139Prime
import SK141Model
import DD12Size

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.BatchGate Erdos366.SingleRuns Erdos366.Phases Erdos366.SplitDigits
open Erdos366.UniformStep (grain pad log_large)
open Erdos366.Skeleton.Prime
open Real
set_option maxHeartbeats 3900000

omit [IsGalois ℚ E] in
theorem supplyPlace1524 {S₀ : Finset ℕ} {p₀ p : ℕ} {u : ℝ}
    (h : PrincipalAt E S₀ p₀ G u p) : Nonempty (PPlace E p) ∧
    ∀ (v : PPlace E p) (g : Gal(E/ℚ)), (primeAt v g).IsPrincipal := by
  have : Fact p.Prime := ⟨h.1⟩
  exact ⟨inferInstance,fun v g =>
    h.2.2.2.2.1 (v.comap g.toRingHom).val (v.comap g.toRingHom).property⟩

omit [IsGalois ℚ E] in
theorem runBand1524 {β : Type} {k e : ℕ} (B : Board β E G k e) {C₀ : ℝ} (cap : B.C ≤ C₀)
    (large : 2*(3+C₀) ≤ (log G)^8) (s : Fin (k+1)) (b : Block B s) :
    amount B s b ∈ Set.Icc (1/(2*e:ℝ)*(log G)^8) (((k:ℝ)+3)*(log G)^8) := by
  obtain ⟨lo,hi⟩ := abs_le.mp (amount_bounds B s b)
  have he : 1 ≤ (e:ℝ) := by exact_mod_cast B.he
  have pos : (0:ℝ) < 2*e := by linarith
  have lp : 0 ≤ (log G)^8 := by positivity
  constructor
  · rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ pos).mpr
    linarith only [large,cap,lo]
  · have w := (mul_le_mul_of_nonneg_left he (le_trans zero_le_one (amount_ge B s b)))
    have t := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ k+3 by linarith [Nat.cast_nonneg (α:=ℝ) k]) lp
    linarith only [hi,large,cap,w,t,lp]

theorem gridBand1524 {k e : ℕ} (he : 0 < e) (hg : 1 ≤ G) (hl : 1 ≤ (log G)^8)
    (m : Circles k → ℕ)
    (band : ∀ i, target k G (log G) i ≤ pad G/100*m i ∧
        pad G/100*m i ≤ target k G (log G) i+1) (i : Circles k) :
    pad G/100*m i ∈ Set.Icc (1/(2*e:ℝ)*(log G)^8) (((k:ℝ)+3)*(log G)^8) ∨
    pad G/100*m i ∈ Set.Icc (1/(2*e:ℝ)*(G:ℝ)^6) (((k:ℝ)+3)*(G:ℝ)^6) := by
  have e₁ : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have h : 1/(2*e:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2*(e:ℝ))).mpr (by linarith)
  obtain ⟨low,high⟩ := band i
  cases i with
  | none =>
    right
    simp only [target] at low high
    have hG : 1 ≤ (G:ℝ)^6 := one_le_pow₀ (by exact_mod_cast hg)
    have a := mul_le_mul_of_nonneg_right h (zero_le_one.trans hG)
    have b := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ k+3 by linarith [Nat.cast_nonneg (α:=ℝ) k])
      (zero_le_one.trans hG)
    constructor <;> linarith only [a,b,hG,low,high]
  | some s =>
    left
    simp only [target] at low high
    have hs : (s.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ s.isLt
    have a := mul_le_mul_of_nonneg_right
      (h.trans (show (1:ℝ) ≤ s.val + 1 by linarith [Nat.cast_nonneg (α:=ℝ) s.val]))
      (zero_le_one.trans hl)
    have b := mul_le_mul_of_nonneg_right hs (zero_le_one.trans hl)
    constructor <;> linarith only [a,b,hl,low,high]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplyPlace1524
#print axioms Erdos366.Skeleton.Neutral.runBand1524
#print axioms Erdos366.Skeleton.Neutral.gridBand1524
