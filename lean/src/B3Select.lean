import B3Decay

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

/-- The three properties of a product term used in the conversion. -/
structure Terms (C : Cuts X) (v : AbsoluteValue K ℝ) (S : D → X → K) : Prop where
  regular : ∀ d, C.Decay v (S d)
  nz : ∀ d, S d ≠ 0
  sep : ∀ d e x, S d x ≠ 0 → S e x ≠ 0 → d = e

/-- A tuple of tap indices recovers the assignment on the support.
The tuple type may be Unit for a single assignment. -/
theorem of_taps {C : Cuts X} {S : D → X → K} (h : ∀ d, C.Decay v (S d))
    (hn : ∀ d, S d ≠ 0) (tap : X → I) (code : D → I) (hi : Function.Injective code)
    (read : ∀ d x, S d x ≠ 0 → tap x = code d) : Terms C v S :=
  ⟨h,hn,fun d e x hd he => hi ((read d x hd).symm.trans (read e x he))⟩

def spike (a : X) (c : K) (x : X) : K := if x = a then c else 0

theorem spike_decay (C : Cuts X) (a : X) (c : K) : C.Decay v (spike a c) := by
  refine ⟨1,one_pos,v c + C.size a,fun x => ?_⟩
  by_cases hx : x = a
  · subst x
    simp only [spike, ite_true, one_mul, add_sub_cancel_right]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · simp only [spike, ite_eq_right hx, map_zero]
    exact (Real.exp_pos _).le

/-- A pointwise identity, before summing out the paired coordinates. -/
def Selects (a : D → X) (S : D → X → K) (T : D → Y → K) (M : X × Y → K) : Prop :=
  ∀ d x y, S d x * M (x,y) = if x = a d then T d y else 0

theorem make_converter [Fintype D] [Nonempty D] {C : Cuts X} {E : Cuts Y}
    (hv : IsNonarchimedean v) {S : D → X → K} {T : D → Y → K}
    (hs : Terms C v S) (ht : Terms E v T) :
    ∃ M : X × Y → K, M ≠ 0 ∧ (C.prod E).Decay v M ∧ ∃ a, Selects a S T M := by
  choose a ha using fun d => Function.ne_iff.mp (hs.nz d)
  have hn (d : D) : S d (a d) ≠ 0 := ha d
  let σ (d : D) := spike (a d) (S d (a d))⁻¹
  let M := single σ T
  have sel : Selects a S T M := by
    intro d x y
    dsimp [M, single]
    rw [Finset.mul_sum, Finset.sum_eq_single d]
    · by_cases hx : x = a d
      · subst x
        simp [σ, spike, hn]
      · simp [σ, spike, hx]
    · intro i _ hid
      by_cases hx : x = a i
      · subst x
        have h0 : S d (a i) = 0 := by
          by_contra hd
          exact hid (hs.sep i d (a i) (hn i) hd)
        rw [h0,zero_mul]
      · simp [σ, spike, hx]
    · simp
  refine ⟨M, ?_, single_decay hv (fun d => spike_decay C _ _) ht.regular, a, sel⟩
  intro h0
  let d : D := Classical.arbitrary D
  apply ht.nz d
  funext y
  simpa [h0] using (sel d (a d) y).symm


end
end Erdos366.Prices.Body
