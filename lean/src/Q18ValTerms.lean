import Q18ValBase

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E]
variable {ι : Type} {m : ℕ}

theorem rep_sum [Fintype ι] {x : ι → E} {a : ι → (prism p).R E}
    (h : ∀ j, Represents p (x j) (a j)) :
    Represents p (∑ j, x j) (∑ j, a j) := by
  classical
  suffices ∀ t : Finset ι, Represents p (∑ j ∈ t, x j) (∑ j ∈ t, a j) from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨1,0,by simp,by simp,by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih

variable {b c : ι → Fin m → E} (B : Clearing p b) (C : Clearing p c)
    (F : Coordinates p E m) (u : Fin m → Tilt p)

theorem lifted_other (j : ι) (hs : C.scale j = B.scale j) (he : c j = b j)
    (x : Col ((prism p).R E) m) :
    corrected B.lift F u x j = corrected C.lift F u x j := by
  let t := fun k => cutoff p ((prism p).R E) (u k)
  let y := F (taps t x)
  change (∑ k, B.lift j k * y k) = ∑ k, C.lift j k * y k
  apply Finset.sum_congr rfl
  intro k _
  have hr := C.rep j k
  rw [hs,he] at hr
  rw [(B.rep j k).unique hr]

variable [Fintype ι] (i : ι) (d : ι → E) (z : ι → 𝓞 E)

theorem lifted_terms (hi : c i = ∑ j, d j • b j)
    (hz : ∀ j, C.scale i * d j = (z j : E) * B.scale j) (k : Fin m) :
    C.lift i k = ∑ j, (prism p).const E (z j) * B.lift j k := by
  apply (C.rep i k).unique
  rw [hi,Fintype.sum_apply,Finset.mul_sum]
  refine rep_sum fun j => ?_
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,hz,mul_assoc,mul_comm (z j : E),
    mul_comm ((prism p).const E _)]
  exact (B.rep j k).mul_const (z j)

theorem lifted_formula (hi : c i = ∑ j, d j • b j)
    (hz : ∀ j, C.scale i * d j = (z j : E) * B.scale j)
    (x : Col ((prism p).R E) m) :
    corrected C.lift F u x i =
      ∑ j, (prism p).const E (z j) * corrected B.lift F u x j := by
  let t := fun k => cutoff p ((prism p).R E) (u k)
  let y := F (taps t x)
  change (∑ k, C.lift i k * y k) =
    ∑ j, (prism p).const E (z j) * ∑ k, B.lift j k * y k
  simp only [lifted_terms B C i d z hi hz, Finset.sum_mul, Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

end
end Erdos366.Flag
