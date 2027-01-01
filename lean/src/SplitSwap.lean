import SplitInv

namespace Split366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1300

open Real

/-- For the hexagonal local relation, one may exchange the two coordinates
separately at each index before applying the one-band theorem. -/
theorem swapped (glob : Global Shape.Local)
    (w : Qbar) (R : Finset Qbar)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → Qbar) (q A : ℝ) (g cap : Nat.Primes → ℝ)
    (hw : hex.Root w) (hs : inverseStable w R)
    (avoid : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1)
    (cover : ∀ i, a i / b i ∈ R ∨ (a i / b i)⁻¹ ∈ R)
    (hq : 1 < q) (fg : g.HasFiniteSupport) (fc : cap.HasFiniteSupport)
    (ha : ∀ i (σ : Qbar →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/hex.n) + ‖σ (b i)‖ ^ ((2:ℝ)/hex.n)) ≤ A)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, hex.Local p q (σ (a i) / σ (b i)) (d i) ∧
          hex.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + hex.padMin (σ (a i)) (σ (b i))))
    (hb : 9 + primeSum cap ≤ A) :
    primeSum g ≤
      A + hex.delta + max 0 (log ((hex.n : ℝ) * R.card / 2) + budget q) := by
  classical
  let x i := if a i / b i ∈ R then a i else b i
  let y i := if a i / b i ∈ R then b i else a i
  refine glob hex w R x y q A g cap hw hs avoid ?_ hq fg fc ?_ ?_ hb
  · intro i
    by_cases h : a i / b i ∈ R
    · simpa only [x,y,ite_eq_left h] using h
    · simpa only [x,y,ite_eq_right h,inv_div] using (cover i).resolve_left h
  · intro i σ
    by_cases h : a i / b i ∈ R
    · simpa only [x,y,ite_eq_left h] using ha i σ
    · simpa only [x,y,ite_eq_right h,add_comm] using ha i σ
  · intro p σ
    obtain ⟨d,ok,tot⟩ := hl p σ
    have val (i) : hex.padMin (σ (x i)) (σ (y i)) = hex.padMin (σ (a i)) (σ (b i)) := by
      by_cases h : a i / b i ∈ R
      · simp only [x,y,ite_eq_left h]
      · simp only [x,y,ite_eq_right h,padMin,min_comm]
    refine ⟨d,fun i => ⟨?_,by rw [val]; exact (ok i).2⟩,by simpa only [val] using tot⟩
    by_cases h : a i / b i ∈ R
    · simpa only [x,y,ite_eq_left h] using (ok i).1
    · simpa only [x,y,ite_eq_right h,inv_div] using flipLocal (ok i).1

end
end Split366
#print axioms Split366.swapped
