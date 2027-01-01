import C211End

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus

variable {K A X ν I : Type} [Field K] [Field A]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A}
variable {n D : ℕ} {d : ν →₀ ℕ} {w : ν → ℝ} {s : Finset Plane}
variable {t C δ M : ℝ} {c : I → ℝ} {u : I → Option ν → ℝ}

variable [Fintype X]
variable {P : X → MvPolynomial ν K} {S : X → MvPolynomial (Option ν) K}
variable {i : K →+* A} {formal : I → Bool}

/-- A final interval of exponents, allowing the empty interval, is
specified by one integer. Taking the minimum after inserting the
sentinel nD+1 avoids a separate branch for the empty set. -/
theorem range_tail (hn : 0 < n) (hu : ∀ j, u j none ≤ 0) (D : ℕ)
    (d : ν →₀ ℕ) (C δ : ℝ) (c : I → ℝ) :
    ∃ k ≤ n*D+1, removed d n D C δ c u = Finset.Ico k (n*D+1) := by
  let B := removed d n D C δ c u
  let F := insert (n*D+1) B
  have hF : F.Nonempty := Finset.insert_nonempty ..
  let k := F.min' hF
  have h : k ∈ F := Finset.min'_mem _ hF
  refine ⟨k,Finset.min'_le F _ (Finset.mem_insert_self ..),?_⟩
  ext b
  rw [Finset.mem_Ico]
  constructor
  · intro hb
    exact ⟨Finset.min'_le F _ (Finset.mem_insert_of_mem hb),
      Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩
  rintro ⟨hkb,hb⟩
  rcases Finset.mem_insert.mp h with e|hk
  · exact False.elim ((lt_irrefl b) (hb.trans_le (e ▸ hkb)))
  exact upper_tail hn hu hk hkb (Nat.le_of_lt_succ hb)

/-- In the application of Spectral 4784–4797 the formal shift in D is
negative and the evaluated shift is zero. Every actual cut is a strict
suffix of the exponent range. At least one nonzero coefficient survives. -/
theorem cascade_tail [Fintype I] (hn : 0 < n) (hw : Works i G H J L P w D n d δ)
    (hS : atOne S = P) (hD : ∀ x, (S x).totalDegree ≤ D)
    (hu : ∀ j, formal j = false → u j none = 0) (hneg : ∀ j, u j none ≤ 0) :
    let C := polyValue H L (MvPolynomial.map i ∘ P) w
    let c := prices H J L (MvPolynomial.map i ∘ P) (MvPolynomial.map i ∘ S) w formal u
    ∃ k ∈ Finset.Icc 1 (n*D+1), removed d n D C δ c u = Finset.Ico k (n*D+1) ∧
      ∃ b < k, coeff (tpow S n) (extend d b) ≠ 0 := by
  let C := polyValue H L (MvPolynomial.map i ∘ P) w
  let c := prices H J L (MvPolynomial.map i ∘ P) (MvPolynomial.map i ∘ S) w formal u
  have hr := (hw S hS hD formal u hu).2.1
  obtain ⟨k,hk,he⟩ := range_tail hn hneg D d C δ c
  have hex : ∃ b < k, coeff (tpow S n) (extend d b) ≠ 0 := by
    by_contra! hx
    apply hr
    apply sub_eq_zero.mpr
    calc
      _ = coeff (tpow (atOne S) n) d := by rw [hS]
      _ = _ := by
        rw [split_coeff S hD n d, correction, he]
        symm
        apply Finset.sum_subset
        · intro b hb
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2
        intro b hb hbk
        exact hx b (lt_of_not_ge fun h => hbk (Finset.mem_Ico.mpr ⟨h,Finset.mem_range.mp hb⟩))
  obtain ⟨b,hb,hv⟩ := hex
  exact ⟨k,Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_le b |>.trans_lt hb),hk⟩,
    he,b,hb,hv⟩


end
end Erdos366.Prices.Cut
