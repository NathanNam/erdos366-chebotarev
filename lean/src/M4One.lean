import M4Two

namespace Erdos366.Prices.Mixing
open Erdos366.Prices.Body Erdos366.Prices.Cone
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K A B D : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- One-sided use of continuity. An affine upper bound on the segment
suffices, so no continuity assumption at a coincidence is needed. -/
theorem close_segment {h : Plane → ℝ} (hc : ConvexOn ℝ Set.univ h) {a b : Plane} {c : ℝ}
    (hb : ∀ s : ℝ, 0 < s → s < 1 → c ≤ h (a + s • (b-a))) : c ≤ h a := by
  have he : Tendsto (fun s : ℝ => (1-s)*h a + s*h b) (𝓝[>] 0) (𝓝 (h a)) := by
    have h' : Continuous (fun s : ℝ => (1-s)*h a + s*h b) := by fun_prop
    simpa using (h'.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs ht
  have hw := hc.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.mpr (le_of_lt ht)) (le_of_lt hs)
    (sub_add_cancel 1 s)
  rw [sub_smul, one_smul, show a - s • a + s • b = a + s • (b-a) by rw [smul_sub]; abel] at hw
  exact (hb s hs ht).trans hw

variable [Finite A] [Finite B] [Finite D] [AddCommGroup D]

theorem extra (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) {F : A → K} {G : B → K}
    (hF : F ≠ 0) (hG : G ≠ 0) (f : A → D) {g : B → D} {a : Plane}
    (hg : M.At a g) (b : Plane) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    cost P (L.prod M) (tmul F G) (fun z => f z.1) b ≤
      cost P (loc (L.prod M) b D)
        (record (tmul F G) (fun z => f z.1 + g z.2)) (fun z => g z.1.2) (a + s • (b-a)) := by
  let q := a + s • (b-a)
  have h₁ : (loc M q D).At a (fun z => g z.1) := fun _ _ h => hg _ _ h.1
  have h₂ : (loc M q D).At q (fun z => z.2) := fun _ _ h => h.2 rfl
  have hh (y : B × D) (h : record G g y ≠ 0) : g y.1 = y.2 := by
    by_contra! hn
    exact h (ite_eq_right (Ne.symm hn))
  have h := two_taps hv P L (loc M q D) hF (record_ne hG g) f h₁ h₂ hh b hs ht rfl
  rw [cost_reorder hv P L M F G g (fun z => f z.1 + g z.2) b q] at h
  refine le_trans ?_ h
  rw [cost_fst hv, cost_fst hv]
  exact add_le_add le_rfl (le_cost hv P M G g q)

/-- The first summand need not itself have a local tap for this half. -/
theorem one_side (hv : IsNonarchimedean v) (P : Functional circleWidth v)
    (L : Layout Plane A) (M : Layout Plane B) {F : A → K} {G : B → K}
    (hF : F ≠ 0) (hG : G ≠ 0) (f : A → D) {g : B → D} {a : Plane}
    (hg : M.At a g) (b : Plane) :
    cost P (L.prod M) (tmul F G) (fun z => f z.1) b ≤
      cost P (L.prod M) (tmul F G) (fun z => f z.1 + g z.2) b := by
  let H := tmul F G
  let k := fun z : A × B => f z.1 + g z.2
  let W := loc (L.prod M) b D
  let l := fun z : (A × B) × D => g z.1.2
  have h : W.At a l := fun _ _ h => hg _ _ h.1.2
  have hn := prod_ne hF hG
  have hle := close_segment (tap_convex hv P W (record_ne hn k) l) (a := a) (b := b)
    (c := (cost P (L.prod M) H (fun z => f z.1) b).unbotD 0)
    (fun _ hs ht => WithBot.unbotD_mono (mt P.zero.mp (record_ne hn _))
      (extra hv P L M hF hG f hg b hs ht))
  rw [copy_at hv P W _ h] at hle
  exact (cost_real P _ hn _ b).symm.le.trans
    ((WithBot.coe_le_coe.mpr hle).trans (cost_real P _ hn k b).le)

end
end Erdos366.Prices.Mixing
