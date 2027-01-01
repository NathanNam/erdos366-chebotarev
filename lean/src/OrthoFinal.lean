import OrthoChoice
import OrthoSlack

/-! At the marked rows choose one algebraic exchange frame and keep
the old readout. Only the two squared norm tests are conditional. -/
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

theorem slack_bound (x y c d : K) (d₀ : Listing (Aut K)) (J : ℕ) (hn : 1 ≤ n) :
    let A := construct x y c d n J d₀
    ∀ (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ),
      ColumnBudgetTwo (limitRows A r τ) → RowBudgetTwo (limitRows A r τ) →
      Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ <
        (2*((4*(Fintype.card (Aut K):ℝ)*J+3)*n))^2 := by
  let A := construct x y c d n J d₀
  have hc : A.Corner := corner_matrix x y c d allPieces label n _
  have hp : Paths A.X := full_paths x y c d allPieces label n _
  intro _ r τ h₁ h₂
  have hs := slack _ h₁ h₂ (shape hc hp r τ)
  have hb := polynomial hn (Ortho.count x y c d d₀ n J)
  rw [idealHS2_split (limitRows A r) τ (initial_correct hc r τ)]
  linarith only [hs,hb,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) (Fintype.card A.S)]

theorem marked (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) (hn : 1 ≤ n) :
    ∃ t : K, (1-u)*secondC ζ u t - (ζ-ζ^2*u)*firstC ζ u t = 1 ∧
      (∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (i : Fin (n+1)),
        G n i.val (defect ζ u t τ g) < 2) ∧
      let A := construct (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) n J d₀
      ∃ r : InfinitePlace K → A.S → ℝ,
        Attains A (1-u) (ζ-ζ^2*u) ((1+2*ζ)/3) ((1-ζ)/3) (limitRows A r) ∧
        ∀ τ, ColumnBudgetTwo (limitRows A r τ) → RowBudgetTwo (limitRows A r τ) →
          Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ <
            (2*((4*(Fintype.card (Aut K):ℝ)*J+3)*n))^2 := by
  obtain ⟨t,hd,ht,r,hr⟩ := chosen hz hu σ d₀ hj he (by norm_num : (0:ℝ)<1)
  refine ⟨t,hd,fun τ g i => ?_,r,hr,?_⟩
  · simpa only [one_add_one_eq_two] using ht τ g i
  · exact slack_bound (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) d₀ J hn r

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho

#print axioms slack_bound
#print axioms marked
