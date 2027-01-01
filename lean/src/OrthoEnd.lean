import OrthoCount
import OrthoShape

/-! Full schedule. The two unit bounds on the cross blocks imply
a strict polynomial Hilbert-Schmidt estimate with exponent one. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net

theorem polynomial {N s : ℕ} (hn : 1 ≤ n) (hs : s ≤ 2*N*J*(n+1)) :
    (n:ℝ) + ((s:ℝ)+1)^2 < ((4*(N:ℝ)*J+3)*n)^2 := by
  have le : (s:ℝ) ≤ 2*N*J*((n:ℝ)+1) := by exact_mod_cast hs
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (s:ℝ)+1 ≤ (4*(N:ℝ)*J+1)*n := by
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(N:ℝ)*J)
    linarith
  have he := pow_le_pow_left₀ (by positivity) ha 2
  have hx : (0:ℝ) ≤ N*J*(n:ℝ)^2 := by positivity
  nlinarith [sq_nonneg ((n:ℝ)-1)]

theorem schedule_bound (x y c d : K) (d₀ : Listing (Aut K)) (J : ℕ) (hn : 1 ≤ n) :
    let A := construct x y c d n J d₀
    ∀ (r : InfinitePlace K → A.S → ℝ) (τ : K →ₐ[ℚ] ℂ),
      ColumnBudget (limitRows A r τ) → RowBudget (limitRows A r τ) →
      Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ <
        ((4*(Fintype.card (Aut K):ℝ)*J+3)*n)^2 := by
  let A := construct x y c d n J d₀
  have hc : A.Corner := corner_matrix x y c d allPieces label n _
  have hp : Paths A.X := full_paths x y c d allPieces label n _
  intro _ r τ hc' hr
  exact (whole_bound hc hp r τ hc' hr).trans_lt
    (polynomial hn (Ortho.count x y c d d₀ n J))

theorem schedule_result (hd : x*d-y*c=1) (σ : K →+* ℂ) (d₀ : Listing (Aut K))
    (hj : 0 < J) (he : Even n) (hn : 1 ≤ n) :
    let A := construct x y c d n J d₀
    ∃ Y, Attains A x y c d Y ∧ ∀ τ,
      Standard (Y τ) ∧ ScalarShape (Y τ) ∧
      Inputs.idealHS2 (fun ρ i j => Y ρ i j) τ = ((n:ℝ)+1) + otherHS (Y τ) ∧
      (ColumnBudget (Y τ) → RowBudget (Y τ) →
        Inputs.idealHS2 (fun ρ i j => Y ρ i j) τ <
          ((4*(Fintype.card (Aut K):ℝ)*J+3)*n)^2) := by
  let A := construct x y c d n J d₀
  have hc : A.Corner := corner_matrix x y c d allPieces label n _
  have hp : Paths A.X := full_paths x y c d allPieces label n _
  obtain ⟨r,hr,hs⟩ := orthonormal hd σ d₀ hj he
  exact ⟨limitRows A r,hr,fun τ => ⟨initial_correct hc r τ,shape hc hp r τ,
    hs τ,schedule_bound x y c d d₀ J hn r τ⟩⟩

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms schedule_bound
#print axioms schedule_result
