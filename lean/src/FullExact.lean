import FullCap

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

variable {X : Qbar} {u v : Fin 4 → Qbar}
theorem unchanged (hn : 0<n) (hf : Nat.Full 2 n)
    (ha : ¬p.val ∣ n+1) (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=((-(n:ℤ):ℤ):Qbar)) (σ : Qbar →+* PadicAlgCl p.val)
    (hq : 1<q) (s : Bool × Fin 4 → PadicAlgCl p.val)
    (hs : ∀ i, s i = σ (pair u v i) ∨ s i = (σ (pair u v i))⁻¹) :
    obtainable p q s = attainable p q s := by
  apply Set.Subset.antisymm _ lift_scores
  intro c hc
  have le := (best hn hf ha h h' hx σ hq s hs).2 hc
  obtain ⟨d,hd,he⟩ := (Factor366.exact_away hn hf ha h h' hx σ q s hs).1
  refine ⟨fun i => d i-(cap n p-c),fun i => (hd i).mono (by dsimp; linarith),?_⟩
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ]
  norm_num [Fintype.card_prod]
  linarith

end
end Full366
#print axioms Full366.unchanged
