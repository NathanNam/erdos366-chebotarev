import J57Suffix
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Erdos366.Edge MvPolynomial
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

/-- The full transmission entry includes the exact diagonal variable.
The direct and conjugate corrections have the same positive threshold. -/
def EntryScores (S d : ℝ) (w : ι → ℝ) (e : n → ι) (l : n → ℝ)
    (B : Triple n (MvPolynomial ι R)) : Prop :=
  (∀ r, 0 < S * l r / 2 ∧ S * l r / 2 ≤ w (e r) - d) ∧
  ∀ k i, Above (Option.elim' (-d) w)
    (if k = i then w (e i) else max (w (e k)) (w (e i)) - d)
    ((if k = i then X (some (e i)) else 0) + (1-X none) * rename some (B.A k i)) ∧
    Above (Option.elim' (-d) w) (S * l k / 2) ((1-X none) * rename some (B.P k i)) ∧
    Above (Option.elim' (-d) w) (S * l k / 2) ((1-X none) * rename some (B.Q k i))

def Scored (S d : ℝ) (w : ι → ℝ) (bs : List (Link ι n)) (ps : Program ι n R) : Prop :=
  List.Forall₂ (fun b p => p.1 = b.e ∧ EntryScores S d w p.1 b.l p.2) bs ps

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)

/-- Spectral 4422–4437 on the polynomial program used in the approximation.
One threshold works simultaneously on every edge. The choice precedes
the weight function, embedding, accuracy and program. -/
theorem prepared_scores (bs : List (Link ι n))
    (hl : ∀ b ∈ bs, ∀ i, 0 < b.l i) (shift : ι → ℝ) (d : ℝ) (hd : 0 ≤ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ S ≥ M, ∀ w : ι → ℝ, (∀ j, 0 ≤ w j) →
      (∀ b ∈ bs, ∀ i, w (b.e i) = S * b.l i + shift (b.e i)) →
      ∀ (σ : R →+* ℂ) (δ : ℝ) (ps : Program ι n R),
        Prepared ρ T σ δ bs ps → Scored S d w bs ps := by
  induction bs with
  | nil =>
    refine ⟨1,zero_lt_one,?_⟩
    intro S hS w hw he σ δ ps hp
    cases ps with
    | nil => exact .nil
    | cons => exact False.elim hp
  | cons b bs ih =>
    obtain ⟨M,hM,hm⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem b ha))
    obtain ⟨N,_,hn⟩ := score_threshold (R := R) b.e b.l (shift ∘ b.e)
      (hl b List.mem_cons_self) b.hi d hd
    refine ⟨max M N,hM.trans_le (le_max_left _ _),?_⟩
    intro S hS w hw he σ δ ps hp
    rcases ps with _ | ⟨⟨e,B⟩,ps⟩
    · exact False.elim hp
    obtain ⟨rfl,hb,_,ht⟩ := hp
    obtain ⟨h₀,h₁,h₂⟩ := hn S (max_le_iff.mp hS).2 w hw (he b List.mem_cons_self)
    refine List.Forall₂.cons ⟨rfl,h₀,?_⟩ (hm S (max_le_iff.mp hS).1 w hw
      (fun a ha => he a (List.mem_cons_of_mem b ha)) σ δ ps ht)
    intro k i
    obtain ⟨⟨hA,_⟩,⟨hP,_⟩,⟨hQ,_⟩⟩ := hb k i
    exact ⟨h₁ k i _ hA,h₂ k _ hP,h₂ k _ hQ⟩
end
end Erdos366.Chain

