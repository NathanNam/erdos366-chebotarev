import SK1655End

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


open Erdos366.QuotientTerm
open Erdos366.ShadowGate (radius ready_eventually)
open Erdos366.UniformStep (grain log_large pad_budget grain_le)
open Erdos366.RawPacket (Centered)
open Real Module
omit [IsGalois ℚ E] [Fintype L]

def eps1787 (t : Tree L Unit) (G : ℕ) :=
  (batch G:ℝ) * (rootSector t).mass * grain G

theorem pos1787 (t : Tree L Unit) (G : ℕ) : 0 < eps1787 t G :=
  mul_pos (mul_pos (batch_pos G) (rootSector t).mass_pos) (exp_pos _)

def amount1787 (E : Type) [Field E] [NumberField E] (t : Tree L Unit) (G : ℕ) :=
  let e := phase1503 E t G
  e+e+((finrank ℚ E:ℝ)*e+eps1787 t G)

theorem amountPos1787 (E : Type) [Field E] [NumberField E] (t : Tree L Unit) (G : ℕ) :
    0 < amount1787 E t G := by
  have he : 0 ≤ phase1503 E t G := by
    have := log_natCast_nonneg G
    unfold phase1503 Erdos366.TwoCuts.expense Erdos366.TwoCuts.toll
      Erdos366.ShadowGate.cap Erdos366.ShadowGate.marker Erdos366.ShadowGate.slack
    positivity
  have hp := pos1787 t G
  unfold amount1787
  dsimp only
  positivity

theorem small1787 (E : Type) [Field E] [NumberField E] (shape : Tree L Unit)
    (D : ℝ) (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (t : Tree L Unit), depth t ≤ depth shape →
      Erdos366.RawPacket.Centered (radius G) (rootSector t) →
      ∀ w : ℝ, (rootSector t).mass ≤ w →
        D * amount1787 E t G / ((batch G:ℝ) * w) ≤ tiny k G := by
  filter_upwards [ready_eventually (depth shape) (finrank ℚ E) ((k+1:ℕ):ℝ),
    log_large ((k+1:ℕ):ℝ),eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (|D| * (3+(finrank ℚ E:ℝ))))]
    with G ready large hg size t ht hj w hw
  have hp : 0 < (G:ℝ) := Nat.cast_pos.mpr hg
  let B := (batch G:ℝ) * (rootSector t).mass
  let A := (batch G:ℝ) * w
  let R := B * tiny (k+1) G
  have bp : 0 < B := mul_pos (batch_pos G) (rootSector t).mass_pos
  have ha : B ≤ A := mul_le_mul_of_nonneg_left hw (batch_pos G).le
  have hR : 0 ≤ R := mul_nonneg bp.le (by unfold tiny; positivity)
  have grain_small : grain G ≤ tiny (k+1) G := by
    have one : 1 ≤ log G := le_trans (by exact_mod_cast Nat.succ_pos k) large
    have h := large.trans (le_self_pow₀ one (show (2:ℕ) ≠ 0 by decide))
    unfold grain tiny
    rw [one_div,← exp_log (pow_pos hp (k+1)),←exp_neg,Real.log_pow]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right h (zero_le_one.trans one)]
  have fee : phase1503 E t G ≤
      (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-((k+1:ℕ):ℝ)) / 4 :=
    Erdos366.TwoCuts.tree_bound finrank_pos ready ht hj (Erdos366.PacketFamily.coord_card E G)
  rw [Real.rpow_neg hp.le,Real.rpow_natCast,← one_div] at fee
  have fe : phase1503 E t G ≤ R := fee.trans (div_le_self hR (by norm_num))
  have eps : eps1787 t G ≤ R := mul_le_mul_of_nonneg_left grain_small bp.le
  have cost : amount1787 E t G ≤ (3+(finrank ℚ E:ℝ))*R := by
    unfold amount1787
    dsimp only
    linarith only [fe,eps,mul_le_mul_of_nonneg_left fe (Nat.cast_nonneg (α:=ℝ) (finrank ℚ E))]
  apply (div_le_iff₀ (bp.trans_le ha)).mpr
  calc
    _ ≤ |D| * ((3+(finrank ℚ E:ℝ))*R) :=
      mul_le_mul (le_abs_self D) cost (amountPos1787 E t G).le (abs_nonneg _)
    _ = |D| * (3+(finrank ℚ E:ℝ))*R := (mul_assoc ..).symm
    _ ≤ (G:ℝ)*R := mul_le_mul_of_nonneg_right size hR
    _ = tiny k G * B := by unfold R tiny; rw [pow_succ (G:ℝ) k]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by unfold tiny; positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.eps1787
#print axioms Erdos366.Skeleton.Neutral.pos1787
#print axioms Erdos366.Skeleton.Neutral.amount1787
#print axioms Erdos366.Skeleton.Neutral.amountPos1787
#print axioms Erdos366.Skeleton.Neutral.small1787
