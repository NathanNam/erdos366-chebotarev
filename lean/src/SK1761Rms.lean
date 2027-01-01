import SK1761Step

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


open Erdos366.QuotientTerm Erdos366.RegisterGate Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate
open scoped BigOperators NumberField
open Real
set_option maxHeartbeats 9400000
set_option maxRecDepth 18000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
open scoped NNRat
open Finset Module
def frameMean1761 (f : Frame G δ Unit tag I tr) (i : L) : ℝ :=
  letI := (fromFrame1505 f).leaf.fin i
  𝔼 z : ↥((fromFrame1505 f).leaf.L i), 𝔼 b, 𝔼 σ : E →+* ℂ, ‖σ (z.val b)‖ ^ 2

omit [IsGalois ℚ E] in
theorem base1761 (f : Frame G δ Unit tag I tr) (i : L) {w g : ℝ}
    (p : Erdos366.MomentProof.LogPrices E w g ((fromFrame1505 f).leaf.L i)) :
    frameMean1761 f i ≤
      exp (w + (GainLink.fieldDisc E - log (2*π*exp 1))/2 + 3*Erdos366.MomentProof.bump g) ^ 2 := by
  let A := (fromFrame1505 f).leaf.L i
  let fi := (fromFrame1505 f).leaf.fin i
  have logbound := p.2.2.2.2 fi
  have hmean : frameMean1761 f i =
      (∑ z : ↥A, Erdos366.CollisionGate.energy z.val) /
        ((Nat.card ↥A:ℝ) * ((batch G:ℝ)*finrank ℚ E)) := by
    simp only [frameMean1761,A,expect_eq_sum_div_card,card_univ,Embeddings.card,
      Fintype.card_fin,← Finset.sum_div,div_div,Nat.card_eq_fintype_card,
      Erdos366.CollisionGate.energy,mul_comm,mul_assoc]
  change log (√((∑ z : ↥A, Erdos366.CollisionGate.energy z.val) /
    ((Nat.card ↥A:ℝ) * ((batch G:ℝ)*finrank ℚ E)))) ≤ _ at logbound
  rw [← hmean] at logbound
  apply (Real.sqrt_le_iff.mp ?_).2
  rcases (Real.sqrt_nonneg (frameMean1761 f i)).eq_or_lt with h|h
  · rw [←h]
    exact (exp_pos _).le
  · exact (Real.log_le_iff_le_exp h).mp logbound

theorem young1761 {u v K T C : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ K) (ht : 0 ≤ T)
    (hc : 0 ≤ C) (h : v ≤ K*u+T) :
    C*v^2 ≤ (K*C+T)*(K*u^2+T*C) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h 2) hc).trans ?_
  nlinarith only [mul_nonneg (mul_nonneg hk ht) (sq_nonneg (u-C))]

omit [IsGalois ℚ E] in
theorem energy1761 {f g : Frame G δ Unit tag I tr} {i : L} {K C A : ℝ}
    (hk : 0 ≤ K) (hc : 0 < C)
    (move : projection1761 f g i A (fun _ => K)) (h : frameMean1761 f i ≤ C^2) :
    frameMean1761 g i ≤ (K*C + exp A)^2 := by
  let := (fromFrame1505 f).leaf.fin i
  let := (fromFrame1505 g).leaf.fin i
  let := (fromFrame1505 g).leaf.ne i
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp (by
    exact_mod_cast (batch_pos G))
  obtain ⟨u,ue,uz⟩ := move
  have pt (z : ↥((fromFrame1505 g).leaf.L i)) (b : Fin (batch G)) (σ : E →+* ℂ) :
      C*‖σ (z.val b)‖^2 ≤
      (K*C+exp A)*(K*‖σ ((u z).val b)‖^2+exp A*C) := by
    obtain ⟨w,hw,hw'⟩ := uz z b σ
    exact young1761 (norm_nonneg _) hk (exp_pos A).le hc.le
      ((norm_le_norm_sub_add (σ (z.val b)) (σ w)).trans (add_le_add hw' hw))
  have e := expect_le_expect (s:=Finset.univ) fun z _ =>
    expect_le_expect (s:=Finset.univ) fun b _ =>
      expect_le_expect (s:=Finset.univ) fun σ _ => pt z b σ
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const] at e
  rw [ue (fun z => 𝔼 b, 𝔼 σ : E →+* ℂ, ‖σ (z.val b)‖^2)] at e
  apply le_of_mul_le_mul_left _ hc
  refine e.trans ?_
  calc
    _ ≤ (K*C+exp A)*(K*C^2+exp A*C) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h hk) le_rfl) (by positivity)
    _ = C * (K*C+exp A)^2 := by ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.frameMean1761
#print axioms Erdos366.Skeleton.Neutral.base1761
#print axioms Erdos366.Skeleton.Neutral.young1761
#print axioms Erdos366.Skeleton.Neutral.energy1761
