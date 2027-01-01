import CZ12Slot

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale
open Erdos366.UniformStep Erdos366.SourceCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Cone.Proof
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.ProbeCalculus
variable {β : Type} {G : ℕ} {V : ℝ}

def atLeaf (l : β) (a : Multiplier E) (i : β) : Multiplier E :=
  if i = l then a else ⟨1,one_ne_zero⟩

theorem used_single (r : Entry β E) (i : β) :
    used [r] i = if i = r.leaf then {r.aut} else ∅ := by
  by_cases h : i = r.leaf
  · subst i; ext t; simp [used, eq_comm]
  · simp [used,h,Ne.symm h]

theorem single_slot {l : β} {g : Gal(E/ℚ)} {v : PPlace E p} {a : Multiplier E}
    (sp : Split E p) (gen : Generates v {g} a) (r : Entry β E)
    (hl : r.leaf = l) (hg : r.aut = g)
    (low : width r ≤ Real.log p) (high : Real.log p ≤ width r + grain G)
    (ha : ∀ σ : E →+* ℂ, Real.log ‖σ a.value‖ ≤ V)
    (zero : 0 ≤ V) (hp : Real.log p ≤ V) :
    Slot G V p [r] (atLeaf l a) := by
  subst l g
  refine ⟨sp,?_,?_,hp,v,?_⟩
  · intro i t ht
    rw [used_single] at ht
    split at ht
    next e =>
      subst i
      have := Finset.mem_singleton.mp ht
      subst t
      exact Or.inr ⟨r,by simp [pieces],low,high⟩
    next => simp at ht
  · intro i σ
    by_cases e : i = r.leaf
    · rw [atLeaf,ite_eq_left e]
      have nz := RingOfIntegers.coe_ne_zero_iff.mpr a.ne
      exact (Real.log_le_iff_le_exp
        (norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr nz))).mp (ha σ)
    · rw [atLeaf,ite_eq_right e]
      change ‖σ ((1:𝓞 E) : E)‖ ≤ _
      rw [RingOfIntegers.coe_eq_algebraMap,map_one,map_one,norm_one]
      exact Real.one_le_exp_iff.mpr zero
  · intro i
    rw [used_single,atLeaf]
    by_cases e : i = r.leaf
    · simpa only [ite_eq_left e] using gen
    · simp [e,Generates]

end
end Erdos366.RunFactors
