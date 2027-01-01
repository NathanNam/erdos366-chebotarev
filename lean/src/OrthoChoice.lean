import OrthoReread
import OrthoLabels

/-! Pick one algebraic companion for any given degree and tolerance.
The original companion reads every cut. The polynomial test here
still has to be identified with the row and column norms. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}

open Net
variable {ζ u : K}

theorem select_companion (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : K, (1-u)*secondC ζ u t - (ζ-ζ^2*u)*firstC ζ u t = 1 ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (i : Fin (n+1)),
        G n i.val (defect ζ u t τ g) < 1+ε := by
  obtain ⟨t,hd,ht⟩ := labels hz hu
  have hs : ∀ᶠ l in atTop, ∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (i : Fin (n+1)),
      G n i.val (defect ζ u (t l) τ g) < 1+ε := by
    refine Filter.eventually_all.mpr fun τ => Filter.eventually_all.mpr fun g =>
      Filter.eventually_all.mpr fun i => ?_
    exact (ht τ g n i.val).eventually (gt_mem_nhds (by linarith : (1:ℝ) < 1+ε))
  obtain ⟨l,hl⟩ := hs.exists
  exact ⟨t l,hd l,hl⟩

theorem chosen (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : K, (1-u)*secondC ζ u t - (ζ-ζ^2*u)*firstC ζ u t = 1 ∧
      (∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (i : Fin (n+1)),
        G n i.val (defect ζ u t τ g) < 1+ε) ∧
      let A := construct (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) n J d₀
      ∃ r : InfinitePlace K → A.S → ℝ,
        Attains A (1-u) (ζ-ζ^2*u) ((1+2*ζ)/3) ((1-ζ)/3) (limitRows A r) := by
  obtain ⟨t,hd,ht⟩ := select_companion hz hu n hε
  exact ⟨t,hd,ht,independent hd (companion u hz) σ d₀ hj he⟩

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho

#print axioms select_companion
#print axioms chosen
