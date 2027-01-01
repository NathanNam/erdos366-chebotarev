import FactorReach
import SplitInv

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

variable {X : Qbar} {u v : Fin 4 → Qbar}

def attainable (p : Nat.Primes) (q : ℝ) (s : Bool × Fin 4 → PadicAlgCl p.val) : Set ℝ :=
  {g | ∃ d : Bool × Fin 4 → ℝ, (∀ i, hex.Local p q (s i) (d i)) ∧ 8*g = ∑ i, d i}

/-- Each ratio may also be replaced by its reciprocal. No constraint on q or
    fullness of the successor is necessary for this local calculation. -/
theorem exact_away (hn : 0<b) (hf : Nat.Full 2 b)
    (ha : ¬p.val ∣ b+1) (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=((-(b:ℤ):ℤ):Qbar)) (σ : Qbar →+* PadicAlgCl p.val)
    (q : ℝ) (s : Bool × Fin 4 → PadicAlgCl p.val)
    (hs : ∀ i, s i = σ (pair u v i) ∨ s i = (σ (pair u v i))⁻¹) :
    IsGreatest (attainable p q s) (cap b p) := by
  have lim {g q : ℝ} (i : Bool × Fin 4)
      (hg : hex.Local p q (σ (pair u v i)) g) :
      g ≤ limit b p (padVal (σ (pair u v i))) ∧ g ≤ 0 := by
    obtain ⟨Y,hy,e⟩ := pair_root h h' hx σ i
    have z := vExact_padVal ((map_ne_zero_iff σ σ.injective).mpr (pair_nz h h' i))
    exact point_cap hn hf ha (by simpa using hy : Y^2=-(b:PadicAlgCl p.val)) e z hg
  have bound {q : ℝ} {d : Bool × Fin 4 → ℝ}
      (hd : ∀ i, hex.Local p q (σ (pair u v i)) (d i)) : ∑ i, d i ≤ 8*cap b p := by
    rw [← sum_limit h h' σ]
    exact Finset.sum_le_sum fun i _ => (lim i (hd i)).1
  constructor
  · obtain ⟨d,hd,ld⟩ := reaches hn hf ha h h' hx σ
    refine ⟨d,?_,le_antisymm ld (bound hd)⟩
    intro i
    have u := retune (q':=q) (hd i) (lim i (hd i)).2
    rcases hs i with he|he
    · rwa [he]
    · rw [he]; exact Split366.flipLocal u
  · rintro c ⟨d,hd,he⟩
    have y (i) : hex.Local p q (σ (pair u v i)) (d i) := by
      have k := hd i
      rcases hs i with e|e
      · rwa [e] at k
      · rw [e] at k
        simpa using Split366.flipLocal k
    linarith only [he,bound y]

theorem exact_original (hn : 0<b) (hf : Nat.Full 2 b)
    (ha : ¬p.val ∣ b+1) (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=((-(b:ℤ):ℤ):Qbar)) (σ : Qbar →+* PadicAlgCl p.val) (q : ℝ) :
    IsGreatest (attainable p q (fun i => σ (pair u v i))) (cap b p) :=
  exact_away hn hf ha h h' hx σ q _ (fun _ => .inl rfl)

end
end Factor366
#print axioms Factor366.exact_away
#print axioms Factor366.exact_original
