import CZ12Groups

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.SplitDigits Erdos366.BatchGate
open Erdos366.UniformStep Erdos366.RunFactors
variable {β E : Type} [Field E] [NumberField E] {H G : ℕ}

/-- A band before translation. Several entries may share an index. -/
abbrev Raw (H : ℕ) (β E : Type) [Field E] [NumberField E] := Fin H × Entry β E

def shift (t : Fin H → ℝ) (b : Raw H β E) : Entry β E where
  leaf := b.2.leaf
  aut := b.2.aut
  lo := exp (t b.1) * b.2.lo
  hi := exp (t b.1) * b.2.hi
  height := b.2.height
  pos := mul_pos (exp_pos _) b.2.pos
  order := mul_le_mul_of_nonneg_left b.2.order (exp_pos _).le
  floor := b.2.floor

theorem shift_lo (t : Fin H → ℝ) (b : Raw H β E) :
    log (shift t b).lo = t b.1 + log b.2.lo := by
  rw [shift,log_mul (exp_pos _).ne' b.2.pos.ne', log_exp]

theorem shift_hi (t : Fin H → ℝ) (b : Raw H β E) :
    log (shift t b).hi = t b.1 + log b.2.hi := by
  rw [shift,log_mul (exp_pos _).ne' (b.2.pos.trans_le b.2.order).ne', log_exp]

theorem width_shift (t : Fin H → ℝ) (b : Raw H β E) :
    width (shift t b) = width b.2 := by
  unfold Erdos366.UniformStep.width
  rw [log_div ((shift t b).pos.trans_le (shift t b).order).ne' (shift t b).pos.ne',
    shift_hi,shift_lo,log_div (b.2.pos.trans_le b.2.order).ne' b.2.pos.ne']
  ring

def rawPieces (B : List (Raw H β E)) (l : β) (g : Gal(E/ℚ)) :=
  B.filter fun b => decide (b.2.leaf = l ∧ b.2.aut = g)

theorem shift_pieces (t : Fin H → ℝ) (B : List (Raw H β E)) (l : β) (g : Gal(E/ℚ)) :
    pieces (B.map (shift t)) l g = (rawPieces B l g).map (shift t) := by
  rw [pieces,List.filter_map]
  rfl

/-- The nominal arrangement has exact joins and does not mention
the chosen translations. The integer allows changing representatives. -/
def Joins (x : Fin H → ℝ) (T : ℝ) : List (Raw H β E) → ℝ → ℝ → Prop
  | [],a,b => b = a
  | r::rs,a,b =>
    (∃ z : ℤ, x r.1 + log r.2.lo = a+z*T) ∧ Joins x T rs (a+width r.2) b

theorem nominal_fit {t x : Fin H → ℝ} {T ε a b : ℝ} {B : List (Raw H β E)}
    (phase : ∀ j, ∃ q : ℕ, |t j - (x j + q*T)| < ε/50)
    (h : Joins x T B a b) : Fits T ε (B.map (shift t)) a b := by
  induction B generalizing a with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨⟨z,hz⟩,tail⟩ := h
    obtain ⟨q,hq⟩ := phase r.1
    rw [List.map_cons,Fits,width_shift]
    refine ⟨⟨z + q,?_⟩,ih tail⟩
    rw [shift_lo,Int.cast_add,Int.cast_natCast]
    have he : 0 < ε := by linarith only [hq,abs_nonneg (t r.1 - (x r.1 + q*T))]
    obtain ⟨lo,hi⟩ := abs_lt.mp hq
    exact abs_le.mpr ⟨by linarith only [lo,he,hz],by linarith only [hi,he,hz]⟩

end
end Erdos366.Phases
