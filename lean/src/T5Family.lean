import T5Data

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

variable {I : Type} [Fintype I]

/-- Each existing site can read the common label on the support of
each term. No agreement is required off these supports. -/
def HasCopies (C : Cuts X) (S : I → X → K) (f : I → D) (A : Finset Plane) : Prop :=
  ∀ a ∈ A, ∃ g : X → D, C.full.At a g ∧ ∀ i x, S i x ≠ 0 → g x = f i

/-- The actual added basis legs. The new coordinates are indexed by the
points of B, even when some of these points already belong to A. -/
def withTaps (S : I → X → K) (f : I → D) (B : Finset Plane) (x : X × (↥B → D)) : K :=
  ∑ i, S i x.1 * ∏ j : ↥B, (if x.2 j = f i then (1 : K) else 0)

theorem copies_eq {S : I → X → K} {f : I → D} {g : X → D}
    (h : ∀ i x, S i x ≠ 0 → g x = f i) (B : Finset Plane) :
    withTaps S f B = copies (total S) g B := by
  funext x
  have he : copies (total S) g B x =
      ∑ i, S i x.1 * (if ∀ j, x.2 j = g x.1 then (1:K) else 0) := by
    unfold copies total
    split <;> simp
  rw [he, withTaps]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : S i x.1 = 0
  · simp [hi]
  · rw [h i _ hi, Fintype.prod_ite_zero, Finset.prod_const_one]

/-- A single coordinate function suffices without a noncancellation
assumption on terms having the same label. -/
theorem read_total {S : I → X → K} {f : I → D} {C : Cuts X} {A : Finset Plane}
    (ha : A.Nonempty) (h : HasCopies C S f A) :
    ∃ g : X → D, Readable C.full (total S) g A ∧ ∀ B, withTaps S f B = copies (total S) g B := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨g,_,hg⟩ := h a ha
  refine ⟨g,?_,copies_eq hg⟩
  intro b hb
  obtain ⟨k,hk,he⟩ := h b hb
  refine ⟨k,hk,fun x hx => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, S i x ≠ 0 from hx)
  exact (hg i x hi).trans (he i x hi).symm

/-- Recording a label in the ordinary finite block of a format gives a
literal instance. The assignment need not be recoverable from the label. -/
def attach (Z : Format) (S : I → Z.Index → K) (f : I → D) [Fintype D]
    (A : Finset Plane) (i : I) (x : (Z.A × (↥A → D)) × (Fin Z.r → ℕ)) : K :=
  if ∀ j, x.1.2 j = f i then S i (x.1.1,x.2) else 0

def attached (Z : Format) (D : Type) [Fintype D] (A : Finset Plane) : Format where
  A := Z.A × (↥A → D)
  finite := inferInstance
  L := Z.L.prod (sites A D)
  r := Z.r
  z := Z.z

omit [Fintype I] in
theorem has_attached [Fintype D] (Z : Format) (S : I → Z.Index → K) (f : I → D)
    (A : Finset Plane) : HasCopies (attached Z D A).cut (attach Z S f A) f A := by
  intro a ha
  let j : ↥A := ⟨a,ha⟩
  refine ⟨fun x => x.1.2 j,fun _ _ e => e.1.2 j rfl,fun i x hx => ?_⟩
  have hh : ∀ k, x.1.2 k = f i := by
    by_contra h
    exact hx (ite_eq_right h)
  exact hh j

omit [Fintype I] in
theorem decay_attached [Fintype D] (Z : Format) {S : I → Z.Index → K} (f : I → D)
    (A : Finset Plane) (hs : ∀ i, Z.cut.Decay v (S i)) :
    ∀ i, (attached Z D A).cut.Decay v (attach Z S f A i) := by
  intro i
  obtain ⟨ε,hε,c,hc⟩ := hs i
  refine ⟨ε,hε,c,fun x => ?_⟩
  unfold attach
  split
  · exact hc (x.1.1,x.2)
  · rw [map_zero]
    exact (Real.exp_pos _).le

end
end Erdos366.Prices.Tap
