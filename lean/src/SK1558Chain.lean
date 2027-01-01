import SK1558Step
import SK1558Integral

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


section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
    {k u : ℕ}

omit [IsGalois ℚ E] in
theorem delta1558 {m : L → Multiplier E} (i : L)
    {f g : Frame G δ Unit tag I tr} (add : Added m f g) :
    bits1547 g i = bits1547 f i + log (Fintype.card (Residue (m i))) := by
  cases add with
  | mk ds _ _ ns _ _ ch =>
    change Real.log (Nat.card ↥((ns ()).L i)) / (batch G:ℝ) =
      Real.log (Nat.card ↥((ds ()).L i)) / (batch G:ℝ) + _
    let A := (ds ()).L i
    let : Fintype ↥A := (ds ()).fin i
    let : Nonempty ↥A := (ds ()).ne i
    have ha : (Nat.card ↥A:ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
    have hb : (Fintype.card (Residue (m i)):ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have card : Nat.card ↥((ns ()).L i) =
        Nat.card ↥A * (Fintype.card (Residue (m i)))^(batch G) := by
      rw [ch.2.1 () i,← Nat.card_congr (affineEquiv (m i) A),Nat.card_eq_fintype_card,
        Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.card_eq_fintype_card]
    rw [card,Nat.cast_mul,Nat.cast_pow,Real.log_mul ha (pow_ne_zero _ hb),
      Real.log_pow,add_div,mul_div_cancel_left₀ _ (batch_pos G).ne']

omit [IsGalois ℚ E] in
theorem advance1558 (B : Board L E G k u) (s : Signs G k) (a : Fin G) (j : Fin (G^2))
    {P₀ : Supply B} {t : Fin (lengthOf B) → ℝ} (F : Update G δ Unit tag I tr)
    (M : Factors B) (valid : ∀ m q, Added m q (F m q)) (rates : Rates B P₀ t M)
    {V : ℝ} (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (hv : Erdos366.GroupOrder.top k (log G) ≤ V)
    (f : Frame G δ Unit tag I tr) (i : L) (σ : E →+* ℂ) (N : ℕ) (U : ℝ)
    (start : affineBound1558 f i σ (heightAt V N) U) :
    let g := inside B s F M f a (Erdos366.SingleRuns.count B (s a) + 1)
    affineBound1558 g i σ (heightAt V (N + (Erdos366.SingleRuns.count B (s a)+1)))
      (U * exp ((bits1547 g i - bits1547 f i)/(finrank ℚ E:ℝ))) := by
  let g := inside B s F M f a
  let N₀ := Erdos366.SingleRuns.count B (s a) + 1
  let u := fun l (h : l ≤ N₀) (d : Fin l) => M a (s a) (Fin.castLE h d) i
  have aux (l : ℕ) (h : l ≤ N₀) :
      bits1547 (g l) i - bits1547 f i =
        ∑ d : Fin l, log (Fintype.card (Residue (u l h d))) ∧
      affineBound1558 (g l) i σ (heightAt V (N+l))
        (U * ∏ d : Fin l, ‖σ (u l h d).value‖) := by
    induction l with
    | zero =>
      change bits1547 f i - bits1547 f i = _ ∧ affineBound1558 f i σ _ _
      simpa using start
    | succ l ih =>
      let d : Steps B (s a) := ⟨l,h⟩
      obtain ⟨eq,pre⟩ := ih (Nat.le_of_succ_le h)
      have added : Added (M a (s a) d) (g l) (g (l+1)) := by
        rw [show g (l+1) = _ from update_at B s F M f a d]
        exact valid _ _
      rw [Fin.sum_univ_castSucc,Fin.prod_univ_castSucc,delta1558 i added,
        show N+(l+1) = N+l+1 from (Nat.add_assoc _ _ _).symm, ← mul_assoc]
      constructor
      · rw [add_sub_right_comm,eq]
        rfl
      · exact step1558 one fixed (widen_slot hv ((rates a (s a)).1 j d))
          i σ added _ pre
  have result := aux N₀ le_rfl
  have eq : bits1547 (g N₀) i - bits1547 f i =
      ∑ d, log (Fintype.card (Residue (M a (s a) d i))) := result.1
  intro q
  change affineBound1558 (g N₀) i σ _
    (U * exp ((bits1547 (g N₀) i - bits1547 f i)/(finrank ℚ E:ℝ)))
  rw [eq,← factor1558 (fun d => M a (s a) d i) ((rates a (s a)).2 i) σ]
  exact result.2

end
section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame)
open Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 13000000
set_option maxRecDepth 21000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
    {k u : ℕ}

omit [IsGalois ℚ E] in
theorem history1558 (B : Board L E G k u) (s : Signs G k) (j : Picks G)
    {P₀ : Supply B} {t : Fin (lengthOf B) → ℝ} (F : Update G δ Unit tag I tr)
    (M : Factors B) (valid : ∀ m q, Added m q (F m q)) (rates : Rates B P₀ t M)
    {V : ℝ} (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (hv : Erdos366.GroupOrder.top k (log G) ≤ V)
    (f : Frame G δ Unit tag I tr) (i : L) (σ : E →+* ℂ)
    (N : ℕ) (hn : N ≤ G) {R : ℝ}
    (start : 3*(log G)^3 + R ∈ capSet1552 (fromFrame1505 f).leaf i) :
    let g := frames B s F M f N
    affineBound1558 g i σ (heightAt V (clock B s N))
      (exp (3*(log G)^3 + R + (bits1547 g i - bits1547 f i) / (finrank ℚ E:ℝ))) := by
  induction N with
  | zero =>
    intro g
    change affineBound1558 f i σ _ (exp (3*(log G)^3+R+(bits1547 f i-bits1547 f i)/_))
    rw [sub_self,zero_div,add_zero]
    intro z b
    refine ⟨0,?_,?_⟩
    · simpa using (Real.exp_pos (heightAt V (clock B s 0))).le
    · simpa using start.2 z b σ
  | succ N ih =>
    let a : Fin G := ⟨N,hn⟩
    let f₀ := frames B s F M f a.val
    let q := Erdos366.Paths.inside B s F M f₀ a (Erdos366.SingleRuns.count B (s a)+1)
    have old := ih (Nat.le_of_succ_le hn)
    have step := advance1558 B s a (j a) F M valid rates one fixed hv f₀ i σ (clock B s a.val)
      (exp (3*(log G)^3 + R + (bits1547 f₀ i - bits1547 f i) / (finrank ℚ E:ℝ))) old
    dsimp only at step ⊢
    rw [show frames B s F M f (N+1) = q from boundary B s F M f a,
      show clock B s (N+1) = _ from time_next B s a]
    rw [←exp_add,show 3*(log G)^3 + R + (bits1547 f₀ i - bits1547 f i) / (finrank ℚ E:ℝ)
        + (bits1547 q i - bits1547 f₀ i) / (finrank ℚ E:ℝ) =
      3*(log G)^3 + R + (bits1547 q i - bits1547 f i) / (finrank ℚ E:ℝ) by ring] at step
    exact step

omit [IsGalois ℚ E] in
theorem absorb1558 (g : Frame G δ Unit tag I tr) (i : L) {A R M b : ℝ}
    (hA : 0 ≤ A) (hR : A ≤ R) (hM : 0 ≤ M) (hb : b ≤ M+1)
    (h : ∀ σ, affineBound1558 g i σ A (exp (3*(log G)^3 + R + b / (finrank ℚ E:ℝ)))) :
    3*(log G)^3 + (2 + (R + M / (finrank ℚ E:ℝ))) ∈ capSet1552 (fromFrame1505 g).leaf i := by
  let Z := 3*(log G)^3 + (1 + (R + M / (finrank ℚ E:ℝ)))
  have he : (1:ℝ) ≤ finrank ℚ E := by exact_mod_cast (show 1 ≤ finrank ℚ E from finrank_pos)
  have ep := zero_lt_one.trans_le he
  have em := div_nonneg hM ep.le
  have t : 0 ≤ 3*(log G)^3 := by have := log_natCast_nonneg G; positivity
  have cap : A ≤ Z := by unfold Z; linarith only [t,hR,em]
  have den : b/(finrank ℚ E:ℝ) ≤ M/(finrank ℚ E:ℝ)+1 := by
    refine (div_le_div_of_nonneg_right hb ep.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl ((div_le_iff₀ ep).mpr (by simpa using he))
  have main : 3*(log G)^3 + R + b/(finrank ℚ E:ℝ) ≤ Z := by unfold Z; linarith only [den]
  refine ⟨by linarith only [t,hR,hA,em],?_⟩
  intro z j σ
  obtain ⟨w,hw,hz⟩ := h σ z j
  refine (norm_le_norm_sub_add (σ (z.val j)) (σ w)).trans ?_
  refine (add_le_add (hz.trans (exp_le_exp.mpr main)) (hw.trans (exp_le_exp.mpr cap))).trans ?_
  rw [show 3*(log G)^3 + (2 + (R + M / (finrank ℚ E:ℝ))) = Z + 1 by unfold Z; ring,
    exp_add Z 1,←mul_two]
  exact mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos Z).le

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.delta1558
#print axioms Erdos366.Skeleton.Neutral.advance1558
#print axioms Erdos366.Skeleton.Neutral.history1558
#print axioms Erdos366.Skeleton.Neutral.absorb1558
