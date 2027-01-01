import CrossActual

/-! In every positive even degree the full schedule has the prescribed
limiting volumes and a linear Hilbert-Schmidt bound. No row, column,
or polynomial inequalities are hypotheses. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
variable {ζ u : K}

def coeff (K : Type) [Field K] [NumberField K] (J : ℕ) : ℝ :=
  2*(4*(Fintype.card (Aut K):ℝ)*J+3)

theorem coeff_ge (K : Type) [Field K] [NumberField K] (J : ℕ) :
    1 ≤ coeff K J := by
  unfold coeff
  linarith [show 0 ≤ (Fintype.card (Aut K):ℝ)*J by positivity]

theorem small (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (n : ℕ) :
    ∃ t : K, (1-u)*secondC ζ u t - (ζ-ζ^2*u)*firstC ζ u t = 1 ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (i : Fin (n+1)),
        G n i.val (defect ζ u t τ g) < 2 := by
  obtain ⟨t,hd,ht⟩ := select_companion hz hu n (by norm_num : (0:ℝ)<1)
  exact ⟨t,hd,fun τ g i => by simpa only [one_add_one_eq_two] using ht τ g i⟩

theorem middle (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) (hn : 1 ≤ n) :
    ∃ t : K, (1-u)*secondC ζ u t - (ζ-ζ^2*u)*firstC ζ u t = 1 ∧
      let A := construct (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) n J d₀
      ∃ r : InfinitePlace K → A.S → ℝ,
        Owned A (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) r ∧
        Attains A (1-u) (ζ-ζ^2*u) ((1+2*ζ)/3) ((1-ζ)/3) (limitRows A r) ∧
        ∀ τ, Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ <
          (coeff K J * (n:ℝ))^2 := by
  obtain ⟨t,hd,ht⟩ := small hz hu n
  obtain ⟨r,ho,ha⟩ := attained_owners hd (companion u hz) σ d₀ hj he
  refine ⟨t,hd,r,ho,ha,fun τ => ?_⟩
  let A := construct (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) n J d₀
  have hc : A.Corner := corner_matrix _ _ _ _ allPieces label n _
  obtain ⟨h₁,h₂⟩ := budgets hd hc ho τ (ht τ)
  unfold coeff
  rw [mul_assoc 2]
  exact slack_bound (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) d₀ J hn r τ h₁ h₂

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms coeff_ge
#print axioms middle
