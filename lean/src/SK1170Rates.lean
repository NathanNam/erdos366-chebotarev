import SK1160Install
import SK1091End
import SK1158Exact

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


open Real PowerPrice
set_option maxHeartbeats 1600000

/-- Spectral 4045–47. The head takes C₀, independently of the physical frequency. -/
theorem headRate1170 {D : Type} (C₀ : ℝ) (i : D) :
    middle923 (fun _ _ => 1) C₀ i = C₀ := by
  rw [middle923,one_mul,log_exp]
  ring

/-- Spectral 4059–62, on the actual output markers of trial1158. -/
theorem cascadeRate1170 {Λ : Type} {D : Λ → Type} {b : ℕ}
    (hb : 0 < b) (C₀ : ℝ) (r : Mark1106 D n) :
    payment1128 (fun _ _ _ => 1) C₀ b r = sourceFee1091 C₀ (r.2.val / (b:ℝ)) := by
  change pen (1 * exp (-2*C₀)) b r.2.val = _
  rw [normalize1091 C₀ (by exact_mod_cast hb) one_pos,one_mul,log_exp,
    show -(-2*C₀)/2 = C₀ by ring]

/-- Spectral 4759–62. Mode M uses its physical mass m and C₀+1/2.
This identity includes the marker of the constant term. -/
theorem ordinaryRate1170 {A X : Type} (ι : A → Type) (m : A → ℝ)
    (i : A) (hm : 0 < m i) {b : ℝ} (hb : 0 < b) (C₀ : ℝ) (k : Fin (Nat.card X)) :
    auxPay1158 (ι:=ι) m (C₀+1/2) b X (.inr (i,k)) =
      max 0 (k.val / b * (1/2 * log (k.val / b / m i) + C₀)) := by
  change 1 * pen (m i * exp (-2*(C₀+1/2))) b k.val = _
  rw [one_mul,penalty1158 hm hb]

/-- A common α on the physical masses in installed1160 cannot give both
source head normalizations if two incoming masses are different. -/
theorem noCommonRate1170 {D : Type} (p : ℕ → D → ℝ) {i j : D}
    (hi : 0 < p 0 i) (hj : 0 < p 0 j) (hne : p 0 i ≠ p 0 j) (C₀ : ℝ) :
    ¬ ∃ α : ℝ, middle923 p α i = C₀ ∧ middle923 p α j = C₀ := by
  rintro ⟨α,ha,hb⟩
  rw [middle923,log_mul hi.ne' (exp_pos _).ne',log_exp] at ha
  rw [middle923,log_mul hj.ne' (exp_pos _).ne',log_exp] at hb
  have h : log (p 0 i) = log (p 0 j) := by linarith
  exact hne (by simpa only [exp_log hi,exp_log hj] using congrArg exp h)

/-- The obstruction is visible already in the fees at one active power,
without any appeal to the correction matrices or the head construction. -/
theorem noCommonFee1170 {p q b : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q)
    (hb : 0 < b) (C₀ : ℝ) (k : ℕ) (h : 0 < sourceFee1091 C₀ (k/b)) :
    ¬ ∃ α : ℝ, pen (p*exp (-2*α)) b k = sourceFee1091 C₀ (k/b) ∧
      pen (q*exp (-2*α)) b k = sourceFee1091 C₀ (k/b) := by
  rintro ⟨α,ha,hb'⟩
  have hx : (k:ℝ) / b ≠ 0 := by
    intro hz
    simp [sourceFee1091,hz] at h
  rw [normalize1091 α hb hp k,log_mul hp.ne' (exp_pos _).ne',log_exp] at ha
  rw [normalize1091 α hb hq k,log_mul hq.ne' (exp_pos _).ne',log_exp] at hb'
  have h₁ := h.trans_eq ha.symm
  have h₂ := h.trans_eq hb'.symm
  have he := ha.trans hb'.symm
  unfold sourceFee1091 at h₁ h₂ he
  rw [lt_max_iff] at h₁ h₂
  rw [max_eq_right (h₁.resolve_left (lt_irrefl _)).le,
    max_eq_right (h₂.resolve_left (lt_irrefl _)).le] at he
  have hlog : log p = log q := by linarith [mul_left_cancel₀ hx he]
  exact hne (by simpa only [exp_log hp,exp_log hq] using congrArg exp hlog)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.headRate1170
#print axioms Erdos366.Skeleton.Neutral.cascadeRate1170
#print axioms Erdos366.Skeleton.Neutral.ordinaryRate1170
#print axioms Erdos366.Skeleton.Neutral.noCommonRate1170
#print axioms Erdos366.Skeleton.Neutral.noCommonFee1170
