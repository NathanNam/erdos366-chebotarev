import SK1845End
import DE12Frames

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
open Erdos366.RunFactors Erdos366.DigitPrice Erdos366.BatchGate Erdos366.SplitDigits
open Erdos366.DigitLifts Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.UniformStep
open scoped NumberField
omit [IsGalois ℚ E]
variable {p : ℕ} {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  {I : Sector}
open Real
open Erdos366.Paths
open Erdos366.SourceCost
open Erdos366.PacketCosts
variable {V H D : ℝ}

omit [Fintype L] in
theorem coordinate1859 (m : Section1817 E) (hp : 0 < p)
    (hd : ∀ u (σ : E →+* ℂ), ‖σ (m.lift u)‖ ≤ fieldCost E * p)
    (x : 𝓞 E) (u : m.A) (σ : E →+* ℂ)
    (hx : ‖σ x‖ ≤ exp H) (hr : ‖σ m.value‖ ≤ exp D) :
    ‖σ (↑(m.value * x + m.lift u) : E)‖ ≤ exp (nextHeight E p H D) := by
  let φ := σ.comp (algebraMap (𝓞 E) E)
  have h₁ : ‖φ m.value * φ x‖ ≤ exp (H+D) := by
    rw [norm_mul,add_comm,exp_add]
    exact mul_le_mul hr hx (norm_nonneg _) (exp_pos _).le
  have pos : 0 < fieldCost E * (p : ℝ) :=
    mul_pos (lt_of_lt_of_le zero_lt_one (fieldCost_ge E)) (by exact_mod_cast hp)
  have h₂ : ‖φ (m.lift u)‖ ≤ exp (log (fieldCost E * p)) := by
    rw [exp_log pos]
    exact hd u σ
  change ‖φ (m.value * x + m.lift u)‖ ≤ _
  rw [map_add,map_mul,nextHeight,exp_add,exp_log (by norm_num : (0:ℝ) < 2),mul_two]
  exact (norm_add_le _ _).trans (add_le_add
    (h₁.trans (exp_le_exp.mpr (le_max_left _ _))) (h₂.trans (exp_le_exp.mpr (le_max_right _ _))))

theorem one_more1859 {m : L → Section1817 E}
    {q q' : Frame G δ Unit tag I t} {R : List (Entry L E)}
    (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V) (j : ℕ)
    (step : At1845 p R m q) (link : Added1837 m q q')
    (hlog : log p ≤ V) (gen : Generators (fun i => (m i).toMultiplier) V)
    (old : Sized (2*V*(j+1)) q) : Sized (2*V*((j:ℝ)+1+1)) q' := by
  obtain ⟨v,rfl,_,_,ok,_⟩ := step
  have logp : log v.resPrime.val ≤ V := hlog
  have rate : nextHeight E v.resPrime.val (2*V*(j+1)) V ≤ 2*V*((j:ℝ)+1+1) := by
    have two : log 2 ≤ 1 := by
      have hlog := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      linarith only [hlog]
    have digit : log (fieldCost E * v.resPrime.val) ≤ V+V := by
      have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
      rw [log_mul (lt_of_lt_of_le zero_lt_one (fieldCost_ge E)).ne' hp.ne']
      exact add_le_add fixed logp
    have hpos : 0 ≤ V*(j:ℝ) := mul_nonneg (zero_le_one.trans one) (Nat.cast_nonneg _)
    unfold nextHeight
    rw [← le_sub_iff_add_le]
    apply max_le
    · linarith only [one,two]
    · linarith only [one,two,digit,hpos]
  cases link with
  | mk ds left old' ns right new ch =>
    change Envelope ds (2*V*(j+1)) at old
    change Envelope ns _
    refine envelope_mono ?_ rate
    intro a l z i σ
    obtain ⟨⟨x,u⟩,eq⟩ := (Set.ext_iff.mp (ch.2.1 a l) z.val).mp z.property
    rw [← eq]
    exact coordinate1859 (m l) v.resPrime.property.pos (ok l).2.1
      (x.val i) (u i) σ (old a l x i σ) (gen l σ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coordinate1859
#print axioms Erdos366.Skeleton.Neutral.one_more1859
