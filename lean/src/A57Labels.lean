import A57Spacing

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

variable {ι n : Type} [Fintype n] [DecidableEq n]
  (ρ : ι → ℝ) (bs : List (Link ι n)) (e : n → ι) (l : n → ℝ)

def label : n ⊕ (Fin bs.length × n) → ι :=
  Sum.elim e (fun q => (bs.get q.1).e q.2)

variable (h : Function.Bijective (label bs e))

/-- Spectral 3541–3552 and 4085–4091. One phase for each edge and
column. The head is at S² and the remaining spacings are S. -/
def shifted (a S t : ℝ) (j : ι) : ℝ :=
  let p := (Equiv.ofBijective (label bs e) h).symm j
  Sum.elim (fun i => (S^2-t)*l i)
    (fun q : Fin bs.length × n => S*(bs.get q.1).l q.2) p + a*ρ j

theorem shifted_at (a S t : ℝ) (q : n ⊕ (Fin bs.length × n)) :
    shifted ρ bs e l h a S t (label bs e q) =
      Sum.elim (fun i => (S^2-t)*l i)
        (fun r : Fin bs.length × n => S*(bs.get r.1).l r.2) q +
      a*ρ (label bs e q) := by
  have hx : (Equiv.ofBijective (label bs e) h).symm (label bs e q) = q :=
    (Equiv.ofBijective (label bs e) h).symm_apply_apply _
  simp only [shifted,hx]

theorem shifted_spacing (a M C₀ : ℝ) (hl : ∀ i, 0 < l i)
    (hlb : ∀ c ∈ bs, ∀ i, 0 < c.l i) :
    ∃ N : ℝ, 0 < N ∧ ∀ S ≥ N, ∀ t : ℝ, |t| ≤ C₀*S →
      let w := shifted ρ bs e l h a S t
      (∀ j, a*M ≤ w j) ∧ (∀ i k, l k < l i → a*M ≤ w (e i) - w (e k)) := by
  have hc : ∀ j, (∃ i, e i = j) ∨ j ∈ used bs := by
    intro j
    obtain ⟨i,rfl⟩ := h.surjective j
    cases i with
    | inl i => exact .inl ⟨i,rfl⟩
    | inr q => exact .inr ⟨_,List.get_mem _ q.1,q.2,rfl⟩
  obtain ⟨N,hN,hS⟩ := spacing ρ bs e l a M C₀ hl hlb hc
  refine ⟨N,hN,fun S hs t ht => hS S hs t ht _ ?_ ?_⟩
  · exact fun i => shifted_at ρ bs e l h a S t (.inl i)
  intro c hc' i
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc'
  exact shifted_at ρ bs e l h a S t (.inr (j,i))

end
end Erdos366.Affine
