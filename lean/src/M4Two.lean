import M4Exchange
import M4Hull

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem prod_ne {F : A → K} {G : B → K} (hF : F ≠ 0) (hG : G ≠ 0) :
    tmul F G ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hF
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hG
  exact fun h => mul_ne_zero hx hy (congrFun h (x,y))

theorem cost_real [Finite A] [Finite D] (P : Functional circleWidth v) (L : Layout Plane A)
    {F : A → K} (hF : F ≠ 0) (f : A → D) (b : Plane) :
    (↑((cost P L F f b).unbotD 0) : WithBot ℝ) = cost P L F f b := by
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp
    (show cost P L F f b ≠ ⊥ from mt P.zero.mp (record_ne hF f))
  rw [← hr, WithBot.unbotD_coe]

variable [Finite A] [Finite B] [Finite D] [AddCommGroup D]

/-- When the translated second factor already discloses g locally at b,
the sum tap can be replaced by the first tap at identical cost. -/
theorem at_contact (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) (F : A → K) (G : B → K)
    (f : A → D) (g : B → D) (b u : Plane) {a : Plane} {k : B → D}
    (hk : M.At a k) (he : ∀ y, G y ≠ 0 → g y = k y) (ha : a + u = b) :
    cost P (L.prod (M.map (· + u))) (tmul F G) (fun z => f z.1 + g z.2) b =
      cost P (L.prod M) (tmul F G) (fun z => f z.1) b := by
  have hh := hk.map (· + u)
  change (M.map (· + u)).At (a+u) k at hh
  rw [ha] at hh
  have hloc : (L.prod (M.map (· + u))).At b (fun z => k z.2) :=
    fun _ _ h => hh _ _ h.2
  have hre : record (tmul F G) (fun z => f z.1 + g z.2) =
      record (tmul F G) (fun z => f z.1 + k z.2) := by
    apply record_eq_on_support
    intro z hz
    exact congrArg (f z.1 + ·) (he z.2 (right_ne_zero_of_mul hz))
  unfold cost
  rw [hre]
  change cost P (L.prod (M.map (· + u))) (tmul F G) (fun z => f z.1 + k z.2) b =
    cost P (L.prod M) (tmul F G) (fun z => f z.1) b
  rw [add_swap hv P _ _ (fun z => f z.1) hloc, cost_fst hv, cost_fst hv, translate_val hv]

/-- Two equal values at positive parameters force a convex function to have
at least that value at zero. Only the ends of the interval are needed. -/
theorem two_points {h : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ h)
    {s c : ℝ} (hs : 0 < s) (ht : s < 1) (h₁ : h 1 = c) (h₂ : h (1-s) = c) :
    c ≤ h 0 := by
  have H := hc.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) hs.le (sub_nonneg.mpr ht.le)
    (show s + (1-s) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h₁, h₂] at H
  exact le_of_mul_le_mul_left (show s * c ≤ s * h 0 by linarith) hs

theorem two_taps (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) {F : A → K} {G : B → K}
    (hF : F ≠ 0) (hG : G ≠ 0) (f : A → D) {g k : B → D}
    {a q : Plane} (hg : M.At a g) (hk : M.At q k) (he : ∀ y, G y ≠ 0 → g y = k y)
    (b : Plane) {s : ℝ} (hs : 0 < s) (ht : s < 1) (hq : q = a + s • (b-a)) :
    cost P (L.prod M) (tmul F G) (fun z => f z.1) b ≤
      cost P (L.prod M) (tmul F G) (fun z => f z.1 + g z.2) b := by
  have hn := prod_ne hF hG
  let h := fun z : A × B => f z.1 + g z.2
  let c := (cost P (L.prod M) (tmul F G) (fun z => f z.1) b).unbotD 0
  have h1 := at_contact hv P L M F G f g b ((1:ℝ) • (b-a)) hg (fun _ _ => rfl)
    (by rw [one_smul]; abel)
  have h2 := at_contact hv P L M F G f g b ((1-s) • (b-a)) hk he
    (by rw [hq, add_assoc, ← add_smul, add_sub_cancel, one_smul]; abel)
  have H := two_points (shift_convex hv P L M hn h b (b-a)) (c := c) hs ht
    (congrArg (fun t : WithBot ℝ => t.unbotD 0) h1)
    (congrArg (fun t : WithBot ℝ => t.unbotD 0) h2)
  have h0 : (fun x : Plane => x + (0:ℝ) • (b-a)) = id := by funext x; simp
  dsimp only [c,h] at H
  rw [h0, Layout.map_id] at H
  exact (cost_real P _ hn _ b).symm.le.trans
    ((WithBot.coe_le_coe.mpr H).trans (cost_real P _ hn _ b).le)

end
end Erdos366.Prices.Mixing
