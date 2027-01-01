import SK1871End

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
omit [IsGalois ℚ E]


theorem step1872 {R : List (Entry L E)} {m : L → Section1817 E} {V : ℝ} {p : ℕ}
    (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (logp : log p ≤ V) (gen : Generators (fun l => (m l).toMultiplier) V) (i : L)
    {f₀ f g : Frame G δ Unit tag I tr} (slot : At1845 p R m f)
    (add : Added1837 m f g) (j : ℕ)
    {U : (E →+* ℂ) → ℝ} (prev : projection1761 f₀ f i (Erdos366.Paths.heightAt V j) U) :
    projection1761 f₀ g i (Erdos366.Paths.heightAt V (j+1)) (fun σ => U σ * ‖σ (m i).value‖)
 := by
  obtain ⟨v,rfl,sp,_,ok,clear⟩ := slot
  let p := v.resPrime.val
  have prime : p.Prime := v.resPrime.property
  have hd := (ok i).2.1
  have hnext : nextHeight E p (Erdos366.Paths.heightAt V j) V ≤ Erdos366.Paths.heightAt V (j+1) := by
    have two : log 2 ≤ 1 := by
      have hlog := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      linarith only [hlog]
    have digit : log (fieldCost E * p) ≤ V+V := by
      have hp : (0:ℝ) < p := by exact_mod_cast prime.pos
      rw [log_mul (lt_of_lt_of_le zero_lt_one (fieldCost_ge E)).ne' hp.ne']
      exact add_le_add fixed logp
    have hpos : 0 ≤ V*(j:ℝ) := mul_nonneg (zero_le_one.trans one) (Nat.cast_nonneg _)
    unfold nextHeight Erdos366.Paths.heightAt
    rw [Nat.cast_succ,← le_sub_iff_add_le]
    apply max_le
    · linarith only [one,two]
    · linarith only [one,two,digit,hpos]
  cases add with
  | mk ds _ _ ns _ _ ch =>
    let := (ns ()).fin i
    let := (ds ()).fin i
    have inj := inject1817 sp (over v) _ (m i) (ok i) ((ds ()).L i) (clear sp () i)
    obtain ⟨u,ue,uz⟩ := lift1871 (ch.2.1 () i) inj
    obtain ⟨l,le,lp⟩ := prev
    refine ⟨fun z => l (u z).1,fun F => (ue (fun r => F (l r))).trans (le F),?_⟩
    intro z b σ
    obtain ⟨x,hx,hu⟩ := lp (u z).1 b σ
    refine ⟨(m i).value*x+(m i).lift ((u z).2 b),?_,?_⟩
    · exact (coordinate1859 (m i) prime.pos hd x ((u z).2 b) σ hx (gen i σ)).trans
        (exp_le_exp.mpr hnext)
    · have eb : z.val b = (m i).value * (u z).1.val b + (m i).lift ((u z).2 b) := uz z b
      rw [eb]
      let φ := σ.comp (algebraMap (𝓞 E) E)
      change ‖φ ((m i).value * (u z).1.val b + _) - φ ((m i).value * x + _)‖ ≤ _
      rw [map_add,map_add,add_sub_add_right_eq_sub,map_mul,map_mul,← mul_sub,norm_mul,
        mul_comm, mul_right_comm (U σ)]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step1872
