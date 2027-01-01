import I25Estimate
import I25Joint
import I25Asym

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

variable {Q : PlanePrice v} (r : Lifted Q)

theorem converges (w : ν → ℝ) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (hP : P ≠ 0) :
    Tendsto (approx Q L P hP w) atTop
      (𝓝 ((extension r w).real L (insertPoly ∘ P))) := by
  let := Fintype.ofFinite X
  let D := Finset.univ.sup fun x => (P x).totalDegree
  have hD (x : X) : (P x).totalDegree ≤ D :=
    Finset.le_sup (f := fun y => (P y).totalDegree) (Finset.mem_univ x)
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (error_zero (circleWidth s) D (Nat.card ν)).eventually (gt_mem_nhds hε)] with n hn he
  rw [dist_comm,Real.dist_eq]
  exact (estimate r w hs hL hP hD hn).trans_lt he

theorem joint_poly {J : Type} (L : Layout J X) (P : X → MvPolynomial ν A)
    (hP : P ≠ 0) :
    ConvexOn ℝ Set.univ (fun z : (J → Plane) × (ν → ℝ) =>
      (extension r z.2).real (L.map z.1) (insertPoly ∘ P)) :=
  convex_limit (fun n => approx_convex Q L P hP n)
    (fun z => converges r z.2 (L.map z.1) P hP)

end
end Erdos366.Prices.Interp
