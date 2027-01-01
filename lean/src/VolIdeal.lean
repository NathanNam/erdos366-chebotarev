import VolAssembly

/-! A single limiting family of complex coefficients controls every
normalized active minor. The companion and finite profile are fixed. -/
namespace Global366.SlotEnergy.Component.Inputs
open Filter Finset GainLink GainLink.Packet Volume
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K} (D : Inputs x y P S L n)
  (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ)

def idealCut (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k) (τ : K →ₐ[ℚ] ℂ) :
    Matrix (D.Active g u k) (D.Active g u k) ℂ :=
  Matrix.of fun i j => (∑ r, X τ (D.pair g u hu k hk i).val r *
    τ (monomials S n D.flag.d (-y) (-D.flag.c) x g r j.val)) *
      (Real.exp (D.colPrice g τ j.val) : ℂ)

def Ideal (D : Inputs x y P S L n) (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ) : Prop :=
  ∀ (g : Aut K) (m : ℕ) (hm : m < D.mesh.N) (k : ℕ), k < D.maxOrder g (D.mesh.z m) →
    ∀ τ : K →ₐ[ℚ] ℂ, Built (D.idealCut X g (D.mesh.z m) (D.left_pos m hm)
      (k+1) (Nat.succ_pos k) τ)

theorem scaled_entry {I : Type} [Fintype I] (τ : K →ₐ[ℚ] ℂ)
    (A : Matrix I I K) (p : I → ℝ) (i j : I) :
    normalized τ A p i j = τ (A i j) * (Real.exp (p j) : ℂ) := by
  unfold normalized
  rw [Matrix.mul_diagonal]
  rfl

theorem entry_eq (J : D.Plans) (hc : J.c = D.flag.c) (hd : J.d = D.flag.d)
    (g : Aut K) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k)
    (τ : K →ₐ[ℚ] ℂ) (i j : D.Active g u k) :
    (D.replaceFlag J).normCut g u hu k hk τ i j =
      D.idealCut (fun σ a b => σ (J.old a b)) g u hu k hk τ i j := by
  unfold normCut
  erw [scaled_entry]
  change τ (∑ r, J.old (D.pair g u hu k hk i).val r *
    monomials S n J.d (-y) (-J.c) x g r j.val) * (Real.exp (D.colPrice g τ j.val) : ℂ) = _
  rw [hc,hd,map_sum]
  simp only [map_mul,idealCut,Matrix.of_apply]

variable {D X} {F : ℕ → D.Plans}
theorem factor_of_ideal (hc : ∀ l, (F l).c = D.flag.c) (hd : ∀ l, (F l).d = D.flag.d)
    (h : ∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j)))
    (hb : D.Ideal X) : D.Factors F := by
  intro g m hm k hk τ
  refine ⟨_,hb g m hm k hk τ,?_⟩
  intro i j
  simp_rw [fun l => D.entry_eq (F l) (hc l) (hd l) g _ (D.left_pos m hm)
    (k+1) (Nat.succ_pos _) τ i j]
  simp only [idealCut,Matrix.of_apply]
  exact (tendsto_finsetSum _ fun r _ => (h τ _ r).mul_const _).mul_const _

end
end Global366.SlotEnergy.Component.Inputs
#print axioms Global366.SlotEnergy.Component.Inputs.entry_eq
#print axioms Global366.SlotEnergy.Component.Inputs.factor_of_ideal
