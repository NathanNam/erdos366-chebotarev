import AK21Append

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]
variable [NumberField E] [IsGalois ℚ E] (P : Plan k m) (φ : S →+* (prism p).R E)
  (X : Bases S P) (τ : ι → Layer.Slot p E) (q r : ι → ℕ) (c : ι → Fin m → E) [Fintype ι]

/-- The first bound on the prefix protects every coordinate from the
next split. The second equality is on the original indexed rows. -/
def Margin (M : ℝ) : Prop :=
  0 < k ∧ 0 ≤ M ∧ ∀ t, Gaps k M t →
    (∀ i, t (k-1) - M ≤ shifted P t i) ∧
    ∀ u : ℝ, 1 ≤ u →
      signedCost τ q (frame P φ X) c (fun j => u * shifted P t j) =
        sumCost P φ X τ q r c t u

theorem initial (w : Fin m → ℝ) (Y : UnitBasis S m) (h : Triangular (.one w) τ r c) :
    Margin (.one w) φ Y τ q r c ‖w‖ := by
  let D : Part p E := ⟨body τ q (outside φ Y.val Y.property) c h.2,w⟩
  refine ⟨by decide,norm_nonneg _,fun t ht => ⟨(start_uniform 1 D).2.2 t ht |>.1,?_⟩⟩
  intro u _
  unfold sumCost
  rw [Finset.sum_range_one, amount_zero q r h.1]
  exact Split.translate D.block w u (t 0)

omit [Field E] [CommRing S] [NumberField E] [IsGalois ℚ E] [Fintype ι] in
theorem advance (w : Fin n → ℝ) (t : ℕ → ℝ) (M L : ℝ) (hk : 0 < k) (hm : 0 ≤ M)
    (priorBound : ∀ i, t (k-1) - M ≤ shifted P t i)
    (ht : Gaps (k+1) (M + ‖w‖ + |L|) t) :
    (∀ i, t k - (M + ‖w‖ + |L|) ≤ shifted (P.snoc w) t i) ∧
    ∀ u : ℝ, 1 ≤ u → ∀ i j, L + u * (t k + w j) ≤ u * shifted P t i := by
  have last : M + ‖w‖ + |L| ≤ t (k-1) - t k := by
    simpa only [Nat.sub_add_cancel hk] using ht (k-1) (by omega)
  have hd (j) : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j
  constructor
  · intro i
    change _ ≤ Fin.append (shifted P t) (fun j => t k + w j) i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      linarith only [priorBound j,last,hm,abs_nonneg L,norm_nonneg w]
    · rw [Fin.append_right]
      linarith only [hd j,hm,abs_nonneg L,neg_le_abs (w j)]
  · intro u hu i j
    have h₀ : |L| ≤ shifted P t i - (t k + w j) := by
      linarith only [last,priorBound i,le_abs_self (w j),hd j]
    exact mul_gap hu (by linarith only [abs_nonneg L,h₀]) ((le_abs_self _).trans h₀)

end
end Erdos366.ManyBlocks

