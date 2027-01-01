import J57Suffix
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)

variable (σ : R →+* ℂ) {δ : ℝ}

theorem restrict_edge (b : Link ι n) (bs : List (Link ι n))
    {A P Q : Matrix n n (MvPolynomial ι R)}
    (h : Models ρ b.e (circuit ρ 0 bs) b.l b.U (inlet T bs) (central b) σ δ A P Q) :
    ∃ B : Triple n (MvPolynomial ι R), Legal b bs B ∧
      ∀ z ∈ disk ρ, Close (B.map (MvPolynomial.eval₂ σ z)) (exactCoeff ρ T b bs z) δ := by
  let S := used (b :: bs)
  let f := cut (R := R) S
  refine ⟨⟨A.map f,P.map f,Q.map f⟩,?_,?_⟩
  · have hr (p : MvPolynomial ι R) : Restricted S (f p) :=
      fun _ hj => cut_out S p hj
    intro k i
    exact ⟨⟨cut_keeps S (h.1 k i).1,hr _⟩,⟨cut_keeps S (h.2.1 k i).1,hr _⟩,
      ⟨cut_keeps S (h.2.2 k i).1,hr _⟩⟩
  intro z hz k i
  have hy := indicator_disk S hz
  rw [← mask_coeff ρ T b bs z]
  simp only [Triple.map,Matrix.map_apply,f,cut_eval]
  exact ⟨((h.1 k i).2 _ hy).le,((h.2.1 k i).2 _ hy).le,((h.2.2 k i).2 _ hy).le⟩

/-- Prepare the whole list with one accuracy and no phase dependence
outside each suffix. The result precedes all input vectors. -/
theorem prepare (hd : DenseRange σ) {bs : List (Link ι n)}
    (ha : Aligned ρ T bs) (hδ : 0 < δ) :
    ∃ ps, Prepared ρ T σ δ bs ps := by
  induction bs with
  | nil => exact ⟨[],trivial⟩
  | cons b bs ih =>
    obtain ⟨hl,hr,hat⟩ := ha
    obtain ⟨ps,hps⟩ := ih hat
    have hc : ‖central b‖ < 1 := (node_factors b.gp b.ks b.pd b.gu b.gl).2.1
    obtain ⟨A,P,Q,h⟩ := edge_dense ρ b.e _ (circuit_rows ρ 0 bs) b.l
      b.hi b.hu hl hr hc σ hd hδ
    obtain ⟨B,hB,hz⟩ := restrict_edge ρ T σ b bs h
    exact ⟨(b.e,B)::ps,rfl,hB,hz,hps⟩
end
end Erdos366.Chain
