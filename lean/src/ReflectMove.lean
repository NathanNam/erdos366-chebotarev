import ReflectEnergy

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
open OAI.NumberTheory.Transcendence.Arith
variable (k : Aut K) (x : Prof K) (D : Mesh)

def pull (k : Aut K) (x : Prof K) : Prof K := fun g => x (g*k)

omit [IsGalois ℚ K] in
theorem pull_step (h : D.Step x) : D.Step (pull k x) :=
  ⟨h.positive,h.increasing,fun g => h.on_cell (g*k),fun g => h.off_grid (g*k)⟩

theorem arch_pull (φ : K →+* ℂ) :
    archEmbedding D.N D.z (pull k x) φ = archEmbedding D.N D.z x φ := by
  have hp (g : Aut K) : partner φ (g*k) = partner φ g * k := rfl
  have hz (g : Aut K) : partner φ (g*k) = g*k ↔ partner φ g = g := by
    rw [hp,mul_left_inj]
  let f := fun (g : Aut K) => contribution D φ g x
  apply Eq.trans _ (Equiv.sum_comp (Equiv.mulRight k) f)
  refine sum_congr rfl fun g _ => ?_
  change _ = contribution D φ (g*k) x
  rw [contribution]
  by_cases hh : partner φ g = g
  · rw [ite_eq_left hh,ite_eq_left ((hz _).mpr hh)]
    rfl
  · rw [ite_eq_right hh,ite_eq_right (mt (hz _).mp hh),hp]
    rfl

theorem fn_pull {p : Nat.Primes} (v : PPlace K p.val) (u : ℝ) :
    fullFn D.M v (pull k x) u = fullFn D.M v x u := by
  let a := sampleBand p D.M u x
  unfold fullFn fullTotal
  refine congrArg (· / (2:ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg ((1 / (p.val:ℝ)^i.val) * ·) ?_)
  let f := fun g h => fullKernel v i j g h * a j h * a i g
  apply Eq.trans _ (Equiv.sum_comp (Equiv.mulRight k) (fun g => ∑ h, f g h))
  refine sum_congr rfl fun g _ => ?_
  apply Eq.trans _ (Equiv.sum_comp (Equiv.mulRight k) (f (g*k)))
  refine sum_congr rfl fun h _ => ?_
  change _ = fullKernel v i j (g*k) (h*k) * a j (h*k) * a i (g*k)
  rw [kernel_move]
  rfl

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.pull_step
#print axioms Reflection.arch_pull
#print axioms Reflection.fn_pull
