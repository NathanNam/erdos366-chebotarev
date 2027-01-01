import J57Scores
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Erdos366.Edge MvPolynomial
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable {F : Type} [CommRing F] (A : Subring F) (f : R →+* F) (v : ι → F) (D : F)

/-- Evaluation of a restricted polynomial only uses the indicated suffix. -/
theorem restricted_eval {P : MvPolynomial ι R} {J : Set ι} (h : Restricted J P) :
    eval₂ f (J.indicator v) P = eval₂ f v P := by
  rw [P.as_sum,eval₂_sum,eval₂_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [eval₂_monomial,eval₂_monomial]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hmem : j ∈ J := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hj) (h j hn m hm)
  simp only [Set.indicator_of_mem hmem]

variable {b : Link ι n} {bs : List (Link ι n)}

theorem used_cons (h : ∀ j ∈ used (b :: bs), v j ∈ A) :
    ∀ j ∈ used bs, v j ∈ A := by
  rintro j ⟨d,hd,i,rfl⟩
  exact h _ ⟨d,List.mem_cons_of_mem b hd,i,rfl⟩

/-- The gate can be absorbed by one phase generator on the current edge.
No ring membership is needed for D itself, or for phases outside the suffix. -/
theorem group_entry (hf : ∀ x, f x ∈ A)
    (hv : ∀ j ∈ used (b :: bs), v j ∈ A)
    (hd : ∀ j ∈ used (b :: bs), D * v j ∈ A)
    {k : n} {P : MvPolynomial ι R} (hp : Fits (Local b.e b.l k) P)
    (hr : Restricted (used (b :: bs)) P) :
    (1-D) * eval₂ f v P ∈ A := by
  let J := used (b :: bs)
  have h1 (j : ι) : J.indicator v j ∈ A := by
    by_cases hj : j ∈ J
    · rw [Set.indicator_of_mem hj]
      exact hv j hj
    rw [Set.indicator_of_notMem hj]
    exact A.zero_mem
  have h2 (r : n) : D * J.indicator v (b.e r) ∈ A := by
    have hj : b.e r ∈ J := ⟨b,List.mem_cons_self,r,rfl⟩
    rw [Set.indicator_of_mem hj]
    exact hd _ hj
  have h := group_local A f _ D hf h1 h2 hp
  rw [eval₂_mul,eval₂_sub,eval₂_one,eval₂_X,eval₂_rename] at h
  change (1-D) * eval₂ f (J.indicator v) P ∈ A at h
  rwa [restricted_eval f v hr] at h

omit [DecidableEq n] in
theorem group_action {M : Matrix n n F} {x : n → F}
    (hM : ∀ k i, (1-D) * M k i ∈ A) (hx : ∀ i, x i ∈ A) (k : n) :
    (1-D) * (M *ᵥ x) k ∈ A := by
  rw [mulVec,dotProduct,Finset.mul_sum]
  apply A.sum_mem
  intro i _
  rw [← mul_assoc]
  exact A.mul_mem (hM k i) (hx i)

/-- Spectral 4440–4448, evaluated on the entire prepared program.
Only the inputs at positions consumed by the finite recursion are needed. -/
theorem group_output [Fintype ι] {ρ : ι → ℝ} {T : Matrix n n ℂ}
    {σ : R →+* ℂ} {δ : ℝ} {ps : Program ι n R}
    (hp : Prepared ρ T σ δ bs ps)
    (hf : ∀ x, f x ∈ A) (hv : ∀ j ∈ used bs, v j ∈ A)
    (hd : ∀ j ∈ used bs, D * v j ∈ A)
    {u : n → F} {a t : ℕ → n → F} (hu : ∀ i, u i ∈ A)
    (ha : ∀ j < ps.length, ∀ i, a j i ∈ A)
    (ht : ∀ j < ps.length, ∀ i, t j i ∈ A) :
    ∀ k, output f v D a t u ps k ∈ A := by
  induction bs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact hu
    | cons => exact False.elim hp
  | cons b bs ih =>
    rcases ps with _ | ⟨⟨e,B⟩,ps⟩
    · exact False.elim hp
    obtain ⟨rfl,hb,_,hps⟩ := hp
    have hs := ih hps (used_cons A v hv) (used_cons A (fun i => D * v i) hd)
      (fun j hj => ha j (Nat.lt_succ_of_lt hj)) (fun j hj => ht j (Nat.lt_succ_of_lt hj))
    have hloc := ha ps.length (Nat.lt_succ_self _)
    have hbar := ht ps.length (Nat.lt_succ_self _)
    let M := B.map (eval₂ f v)
    have hA (k i : n) : (1-D) * M.A k i ∈ A :=
      group_entry A f v D hf hv hd (trans_has_factor (hb k i).1.1) (hb k i).1.2
    have hP (k i : n) : (1-D) * M.P k i ∈ A :=
      group_entry A f v D hf hv hd (hb k i).2.1.1 (hb k i).2.1.2
    have hQ (k i : n) : (1-D) * M.Q k i ∈ A :=
      group_entry A f v D hf hv hd (hb k i).2.2.1 (hb k i).2.2.2
    intro k
    simp only [output,act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,mul_add]
    exact A.add_mem (A.add_mem (hloc k)
      (A.mul_mem (hv _ ⟨b,List.mem_cons_self,k,rfl⟩) (hs k)))
      (A.add_mem (A.add_mem (group_action A D hA hs k) (group_action A D hP hloc k))
        (group_action A D hQ hbar k))
end
end Erdos366.Chain

