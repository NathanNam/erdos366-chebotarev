import CY11Apply
import CZ12Full

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.ShadowGate Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale
open Erdos366.UniformStep Erdos366.SourceCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Cone.Proof
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.ProbeCalculus
variable {β : Type} {G : ℕ} {V : ℝ}

/-- Inputs selected at a single addition. The prime and the leaf
multipliers stay visible so one can control products over many additions. -/
def Slot (G : ℕ) (V : ℝ) (p : ℕ) (R : List (Entry β E)) (m : β → Multiplier E) : Prop :=
  Split E p ∧ Placed G p R ∧ Generators m V ∧ Real.log p ≤ V ∧
  ∃ v : PPlace E p, ∀ i, Generates v (used R i) (m i)

theorem slot_step {K : Type} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    {m : β → Multiplier E} {c : β → ℝ} (hg : 2 ≤ (G:ℝ)) (hl : 1 ≤ Real.log G)
    (pos : ∀ i, 0 < c i) (ne : R ≠ []) (gap : Separate G c R₀ R)
    (top : ∀ r ∈ R, r.height = marker G) (h : Slot G V p R m) :
    ∃ (v : FinPlace E) (M : ℝ), v.resPrime.val = p ∧
      Step v (M * Real.exp ((G:ℝ)/2)) G R c (pad G) M m ∧
      ∀ a, ∀ r ∈ R₀ a, M * Real.exp G ≤ bottom c (pad G) r := by
  obtain ⟨sp,placed,_,_,w,gen⟩ := h
  obtain ⟨M,hM,old,new⟩ := separator hg pos ne gap
  refine ⟨w.val,M,w.property,step_of_bands ?_ pos hM top new ?_ ?_,old⟩
  · rw [w.property]; exact sp
  · exact gen
  · exact (placement w.val.resPrime.property hl pos (by rw [w.property];exact placed)).2

theorem finish_slot [IsGalois ℚ E] [Fact p.Prime] (v : PPlace E p) (sp : Split E p)
    {R : List (Entry β E)} (full : ∀ i, used R i = Finset.univ)
    (tiles : ∀ i g, Completion (Real.log p) (pad G) R i g)
    (hp : Real.log p ≤ V) :
    Slot G V p R (fun _ => rational E p (Fact.out : p.Prime).pos) := by
  refine ⟨sp,fun i g _ => Or.inl (tiles i g),?_,hp,v,fun i => ?_⟩
  · intro i σ
    change ‖σ ((↑p : 𝓞 E) : E)‖ ≤ _
    rw [RingOfIntegers.coe_eq_algebraMap,map_natCast,map_natCast,Complex.norm_natCast]
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (Fact.out : p.Prime).pos)).mp hp
  · rw [full i]; exact completion_factor sp v

end
end Erdos366.RunFactors
