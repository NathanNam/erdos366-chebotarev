import FactorCyclo
import FactorCert

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

open Weighted93

/-- Now the primitive factor is forced for every perfect cube. -/
theorem all_cubes {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3) :
    primitiveHit n u := by
  apply from_nonsquare hn hf he
  intro k
  refine ⟨?_,no_square_class hn hf he k⟩
  intro h
  have hu : 0<u := by
    by_contra! hz
    rw [show u=0 by omega] at he
    norm_num at he
  rcases le_or_gt k u with t|t
  · linarith only [h,Nat.pow_le_pow_left t 2]
  · linarith only [h,hu,Nat.pow_le_pow_left t 2]

def noOdd (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p%3=1 → Even (n.factorization p)

theorem no_cube (hn : 0<b) (hf : Nat.Full 2 b) (h : noOdd b) (u : ℕ) :
    b+1≠u^3 := by
  intro he
  obtain ⟨p,hp,_,hm,_,_,ho,_⟩ := all_cubes hn hf he
  exact Nat.not_even_iff_odd.mpr ho (h p hp hm)

theorem ceiling (hn : 0<b) (hf : Nat.Full 2 b) (hg : Nat.Full 3 (b+1)) (h : noOdd b) :
    b+1<2^452 ∧ weight (b+1)<2^911 := by
  constructor
  · by_contra! high
    obtain ⟨_,u,he,_⟩ := OcticTail.rigidity hn hf hg high
    exact no_cube hn hf h u he
  · by_contra! high
    obtain ⟨u,he,_⟩ := Mixed366.top_cube hf hg high
    exact no_cube hn hf h u he

end
end Factor366
#print axioms Factor366.all_cubes
#print axioms Factor366.no_cube
#print axioms Factor366.ceiling
