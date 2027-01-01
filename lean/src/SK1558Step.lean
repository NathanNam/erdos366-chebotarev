import SK1547End
import SK1552End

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

def affineBound1558 (f : Frame G δ Unit tag I tr) (i : L) (σ : E →+* ℂ)
    (A U : ℝ) : Prop :=
  ∀ z : ↥((fromFrame1505 f).leaf.L i), ∀ b, ∃ w : 𝓞 E,
    ‖σ w‖ ≤ exp A ∧ ‖σ (z.val b) - σ w‖ ≤ U

omit [IsGalois ℚ E] in
theorem step1558 {R : List (Entry L E)} {m : L → Multiplier E} {V U : ℝ} {p : ℕ}
    (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (slot : Slot G V p R m) (i : L) (σ : E →+* ℂ)
    {f g : Frame G δ Unit tag I tr} (add : Added m f g) (j : ℕ)
    (prev : affineBound1558 f i σ (heightAt V j) U) :
    affineBound1558 g i σ (heightAt V (j+1)) (U * ‖σ (m i).value‖)
    := by
  obtain ⟨sp,_,gen,logp,v,hv⟩ := slot
  have prime : p.Prime := by rw [← v.property]; exact v.val.resPrime.property
  have : Fact p.Prime := ⟨prime⟩
  have hd : (m i).value ∣ (p:𝓞 E) := by
    apply Ideal.mem_span_singleton.mp
    apply (Erdos366.SplitDigits.kernel sp (hv i) _).mpr
    intro g _
    apply (coord_zero sp v g _).mp
    rw [map_natCast,ZMod.natCast_self]
  have hnext : nextHeight E p (heightAt V j) V ≤ heightAt V (j+1) := by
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
    intro z b
    have hz : z.val ∈ (ns ()).L i := z.property
    obtain ⟨⟨u,w⟩,eq⟩ := (Set.ext_iff.mp (ch.2.1 () i) z.val).mp hz
    obtain ⟨x,hx,hu⟩ := prev u b
    refine ⟨(m i).value*x+boundedDigit (m i) (w b),?_,?_⟩
    · exact (coordinate_bound (m i) prime.pos hd x (w b) σ hx (gen i σ)).trans
        (exp_le_exp.mpr hnext)
    · have eb : z.val b = (m i).value * u.val b + boundedDigit (m i) (w b) :=
        congrFun eq.symm b
      rw [eb]
      let φ := σ.comp (algebraMap (𝓞 E) E)
      change ‖φ ((m i).value * u.val b + _) - φ ((m i).value * x + _)‖ ≤ _
      rw [map_add,map_add,add_sub_add_right_eq_sub,map_mul,map_mul,← mul_sub,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.affineBound1558
#print axioms Erdos366.Skeleton.Neutral.step1558
