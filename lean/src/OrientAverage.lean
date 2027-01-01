import OrientConductor
import OrientSpecialReverse

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (v : PPlace K p.val)

def degreeMean (y : Aut K → ℝ) : ℝ := (∑ h, y h) / (Fintype.card (Aut K) : ℝ)

def discShare (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :=
  ord p (discr K : ℂ_[p]) / Module.finrank ℚ K

theorem special_centered (T : Slots K p.val) (i : Fin N) (g : Aut K)
    (y : Aut K → ℝ) (hy : Sided T y) :
    (∑ h, fullKernel v i i g h * (y h - y g)) = degreeMean y - y g := by
  let f : ℕ → ℝ := fun a => y (Function.invFun T.label a) - y g
  have he (t : Aut K) : (y t - y g) = f (T.label t) :=
    congrArg (· - y g) (hy _ _ (Function.invFun_eq (f := T.label) ⟨t,rfl⟩).symm)
  have hl (t : Aut K) : T.label t ∈ Ico 1 p.val := mem_Ico.mpr ⟨T.pos t,T.lt t⟩
  have hh : (∑ t, fullKernel v i i g t * (y t - y g)) =
      (∑ a ∈ Ico 1 p.val, f a) / ((p.val:ℝ)-1) := by
    calc
      _ = ∑ a ∈ Ico 1 p.val, (∑ t ∈ univ.filter (fun t => T.label t = a),
          fullKernel v i i g t) * f a := by
        simp only [sum_mul,sum_filter]
        rw [sum_comm (s := Ico 1 p.val)]
        simp [hl,he]
      _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun a ha => ?_
        by_cases hn : T.label g = a
        · have hz : f a = 0 := by rw [← hn,← he,sub_self]
          rw [hz,mul_zero,zero_div]
        rw [diagonal_other T v i g a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2 hn]
        ring
  rw [hh,← special_weighted T v (show (0:Fin 2) < 1 by decide) g f]
  have hz := special_edge_row T v (show (0:Fin 2) < 1 by decide) g hy
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  simp only [edge,mul_assoc,← mul_sum] at hz
  rw [mul_div_assoc] at hz
  have ha := mul_left_cancel₀ (show (1:ℝ)/(p.val:ℝ)^(1:Fin 2).val ≠ 0 by positivity) hz
  simp only [← he,mul_sub,sum_sub_distrib,← sum_mul,ha,high_mass v (show (0:Fin 2) < 1 by decide),
    one_mul,degreeMean]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms special_centered
