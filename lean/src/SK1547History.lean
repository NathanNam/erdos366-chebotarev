import SK1547Price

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
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder
open scoped BigOperators NumberField
set_option maxHeartbeats 7200000
set_option maxRecDepth 18000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
    {k u : ℕ}

def bits1547 (f : Frame G δ Unit tag I tr) (i : L) :=
  Real.log (Nat.card ↥((fromFrame1505 f).leaf.L i)) / (batch G:ℝ)

omit [IsGalois ℚ E] in
theorem digit1547 {R : List (Entry L E)} {m : L → Multiplier E}
    {V : ℝ} {p : ℕ} (slot : Slot G V p R m) (i : L)
    {f g : Frame G δ Unit tag I tr} (add : Added m f g) :
    bits1547 g i ≤ bits1547 f i + (R.map (mark1547 i)).sum + toll1547 E G := by
  cases add with
  | mk ds _ _ ns _ _ ch =>
    change Real.log (Nat.card ↥((ns ()).L i)) / (batch G:ℝ) ≤
      Real.log (Nat.card ↥((ds ()).L i)) / (batch G:ℝ) + _ + _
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
      Real.log_pow,add_div,mul_div_cancel_left₀ _ (batch_pos G).ne',add_assoc]
    exact add_le_add le_rfl (logSlot1547 slot i)

omit [IsGalois ℚ E] in
theorem history1547 (B : Board L E G k u) (s : Signs G k) (j : Picks G)
    {P₀ : Supply B} {t : Fin (lengthOf B) → ℝ} (F : Update G δ Unit tag I tr)
    (M : Factors B) (valid : ∀ m q, Added m q (F m q)) (rates : Rates B P₀ t M)
    (f : Frame G δ Unit tag I tr) (i : L) (N : ℕ) (hn : N ≤ G) :
    bits1547 (frames B s F M f N) i ≤ bits1547 f i +
      (((initial B s j N).map (Erdos366.Phases.shift t)).map (mark1547 i)).sum +
      (clock B s N:ℝ) * toll1547 E G := by
  induction N with
  | zero => simp [frames,Erdos366.Paths.initial,clock]
  | succ N ih =>
    let a : Fin G := ⟨N,hn⟩
    let old := frames B s F M f a.val
    let prev := initial B s j a.val
    have inside_bound (n : ℕ) (h : n ≤ Erdos366.SingleRuns.count B (s a)+1) :
        bits1547 (inside B s F M old a n) i ≤ bits1547 f i +
          (((grow (addition B (s a) a (j a)) prev n).map (Erdos366.Phases.shift t)).map
            (mark1547 i)).sum + ((clock B s a.val:ℝ) + n) * toll1547 E G := by
      induction n with
      | zero =>
        rw [Nat.cast_zero,add_zero]
        exact ih (Nat.le_of_succ_le hn)
      | succ n ii =>
        let z : Steps B (s a) := ⟨n,h⟩
        have step := digit1547 ((rates a (s a)).1 (j a) z) i
          (valid (M a (s a) z) (inside B s F M old a n))
        have v := ii (Nat.le_of_succ_le h)
        rw [show inside B s F M old a (n+1) = _ from update_at B s F M old a z,
          show grow (addition B (s a) a (j a)) prev (n+1) = _ from
            grow_next (addition B (s a) a (j a)) prev z,
          List.map_append,List.map_append,List.sum_append,Nat.cast_succ]
        unfold Erdos366.SingleRuns.translated at step
        linarith only [v,step]
    change bits1547 (frames B s F M f (a.val+1)) i ≤ bits1547 f i +
      (((initial B s j (a.val+1)).map (Erdos366.Phases.shift t)).map (mark1547 i)).sum +
      (clock B s (a.val+1):ℝ) * toll1547 E G
    rw [boundary,Erdos366.Paths.install,time_next,Nat.cast_add]
    exact inside_bound _ le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bits1547
#print axioms Erdos366.Skeleton.Neutral.digit1547
#print axioms Erdos366.Skeleton.Neutral.history1547
