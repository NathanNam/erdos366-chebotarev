import SK1872End
import SK1870End
import SK1761Chain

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
open Real Module
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
    {k u : ℕ}

omit [IsGalois ℚ E] in

theorem advance1873 (B : Board L E G k u) (s : Signs G k) (a : Fin G) (j : Fin (G^2))
    {P₀ : Supply1856 B} {t : Fin (lengthOf B) → ℝ} (F : Update1843 G δ tag I tr)
    (M : Factors1856 B) (valid : ∀ m q, Safe1842 m q → Added1837 m q (F m q)) (rates : Rates1856 B P₀ t M)
    (bal : ∀ a r l, (∑ d, log (Fintype.card (M a r d l).A)) =
        ∑ d, log (Fintype.card (Residue (M a r d l).toMultiplier)))
    {V : ℝ} (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (hv : Erdos366.GroupOrder.top k (log G) ≤ V)
    (f₀ f : Frame G δ Unit tag I tr) (i : L) (N : ℕ) (U : ℝ)
    (start : projection1761 f₀ f i (Erdos366.Paths.heightAt V N) (fun _ => U)) :
    let g := inside1857 B s F M f a (Erdos366.SingleRuns.count B (s a) + 1)
    projection1761 f₀ g i (Erdos366.Paths.heightAt V (N + (Erdos366.SingleRuns.count B (s a)+1)))
      (fun _ => U * exp ((bits1547 g i - bits1547 f i)/(finrank ℚ E:ℝ))) := by
  let g := inside1857 B s F M f a
  let N₀ := Erdos366.SingleRuns.count B (s a) + 1
  let u := fun l (h : l ≤ N₀) (d : Fin l) => M a (s a) (Fin.castLE h d) i
  have aux (l : ℕ) (h : l ≤ N₀) :
      bits1547 (g l) i - bits1547 f i =
        ∑ d : Fin l, log (Fintype.card ((u l h d).A)) ∧
      projection1761 f₀ (g l) i (Erdos366.Paths.heightAt V (N+l))
        (fun σ => U * ∏ d : Fin l, ‖σ (u l h d).value‖) := by
    induction l with
    | zero =>
      change bits1547 f i - bits1547 f i = _ ∧ projection1761 f₀ f i _ _
      simpa using start
    | succ l ih =>
      let d : Steps B (s a) := ⟨l,h⟩
      obtain ⟨eq,pre⟩ := ih (Nat.le_of_succ_le h)
      have act := actual1858 B s F M f a valid rates j d
      have added := act.2
      have slot := (rates a (s a)).1 j d
      rw [Fin.sum_univ_castSucc,delta1871 i act.1 added,
        show N+(l+1) = N+l+1 from (Nat.add_assoc _ _ _).symm]
      constructor
      · rw [add_sub_right_comm,eq]
        rfl
      · simp only [Fin.prod_univ_castSucc,← mul_assoc]
        exact step1872 one fixed (slot.2.1.trans hv)
            (fun r σ => (slot.2.2 r σ).trans (exp_le_exp.mpr hv))
            i act.1 added _ pre
  have result := aux N₀ le_rfl
  have eq : bits1547 (g N₀) i - bits1547 f i =
      ∑ d, log (Fintype.card ((M a (s a) d i).A)) := result.1
  intro q
  have fac : (fun _ : E →+* ℂ => U * exp ((bits1547 (g N₀) i - bits1547 f i)/(finrank ℚ E:ℝ))) =
      (fun σ : E →+* ℂ => U * ∏ d : Fin N₀, ‖σ (u N₀ le_rfl d).value‖) := by
    funext σ
    rw [eq,bal a (s a) i,← factor1558 (fun d => (M a (s a) d i).toMultiplier) ((rates a (s a)).2 i) σ]
    rfl
  change projection1761 f₀ (g N₀) i _ (fun _ =>
    U * exp ((bits1547 (g N₀) i - bits1547 f i)/(finrank ℚ E:ℝ)))
  rw [fac]
  exact result.2

omit [IsGalois ℚ E] in
theorem history1873 (B : Board L E G k u) (s : Signs G k) (j : Picks G)
    {P₀ : Supply1856 B} {t : Fin (lengthOf B) → ℝ} (F : Update1843 G δ tag I tr)
    (M : Factors1856 B) (valid : ∀ m q, Safe1842 m q → Added1837 m q (F m q)) (rates : Rates1856 B P₀ t M)
    (bal : ∀ a r l, (∑ d, log (Fintype.card (M a r d l).A)) =
        ∑ d, log (Fintype.card (Residue (M a r d l).toMultiplier)))
    {V : ℝ} (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (hv : Erdos366.GroupOrder.top k (log G) ≤ V)
    (f : Frame G δ Unit tag I tr) (i : L) (N : ℕ) (hn : N ≤ G) :
    let g := frames1857 B s F M f N
    projection1761 f g i (Erdos366.Paths.heightAt V (clock B s N))
      (fun _ => exp ((bits1547 g i - bits1547 f i) / (finrank ℚ E:ℝ))) := by
  induction N with
  | zero =>
    intro g
    change projection1761 f f i _ (fun _ => exp ((bits1547 f i-bits1547 f i)/_))
    rw [sub_self,zero_div,exp_zero]
    refine ⟨id,fun _ => rfl,?_⟩
    intro z b σ
    refine ⟨0,?_,?_⟩
    · simpa using (Real.exp_pos (Erdos366.Paths.heightAt V (clock B s 0))).le
    · simp
  | succ N ih =>
    let a : Fin G := ⟨N,hn⟩
    let f₀ := frames1857 B s F M f a.val
    let q := inside1857 B s F M f₀ a (Erdos366.SingleRuns.count B (s a)+1)
    have old := ih (Nat.le_of_succ_le hn)
    have step := advance1873 B s a (j a) F M valid rates bal one fixed hv f f₀ i (clock B s a.val)
      (exp ((bits1547 f₀ i - bits1547 f i) / (finrank ℚ E:ℝ))) old
    dsimp only at step ⊢
    rw [show frames1857 B s F M f (N+1) = q from boundary1857 B s F M f a,
      show clock B s (N+1) = _ from time_next B s a]
    rw [←exp_add,show (bits1547 f₀ i - bits1547 f i) / (finrank ℚ E:ℝ)
        + (bits1547 q i - bits1547 f₀ i) / (finrank ℚ E:ℝ) =
      (bits1547 q i - bits1547 f i) / (finrank ℚ E:ℝ) by ring] at step
    exact step

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.advance1873
#print axioms Erdos366.Skeleton.Neutral.history1873
