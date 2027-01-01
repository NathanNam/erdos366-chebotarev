import U18Scalar

namespace Erdos366.Embedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField MeasureTheory
open Erdos366.Layer Erdos366.Transport Erdos366.Jets
open scoped Classical
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι]

/-- One orientation of each unordered pair of distinct slots. An order
of zero makes every summand containing that index vanish. -/
def unordered (τ : ι → Layer.Slot p E) (q rank : ι → ℕ) : ℝ :=
  ∑ i, ∑ j, if rank i < rank j then (q i:ℝ) * q j *
    contact (τ i).1 (τ i).2 (τ j).1 (τ j).2 else 0

/-- Every injective numbering gives the same answer, including on an
empty list. The proof uses symmetry of the actual discounted contact. -/
theorem unordered_eq [DecidableEq ι] (τ : ι → Layer.Slot p E) (q rank : ι → ℕ)
    (hr : Function.Injective rank) : unordered τ q rank = pairs τ q := by
  let f (i j : ι) : ℝ := if rank i < rank j then (q i:ℝ) * q j *
    contact (τ i).1 (τ i).2 (τ j).1 (τ j).2 else 0
  have hf (i j : ι) : (q i:ℝ)*((q j:ℝ) * edge τ i j) = f i j + f j i := by
    rcases lt_trichotomy (rank i) (rank j) with h|h|h
    · simp only [edge,ite_eq_right (fun (x : j = i) => h.ne.symm (congrArg rank x)),f,ite_eq_left h,
        ite_eq_right (not_lt.mpr h.le),add_zero]
      rw [contact_symm,mul_assoc]
    · have := hr h
      subst j
      simp [edge,f]
    · simp only [edge,ite_eq_right (fun (x : j = i) => h.ne (congrArg rank x)),f,ite_eq_left h,
        ite_eq_right (not_lt.mpr h.le),zero_add]
      ring
  have hsum : (∑ i, ∑ j, f j i) = ∑ j, ∑ i, f j i := Finset.sum_comm
  unfold pairs dots
  simp only [Finset.mul_sum,hf,Finset.sum_add_distrib]
  rw [hsum]
  change (∑ i, ∑ j, f i j) = _
  ring

/-- The pointwise summand in 7550–7563. Take the actual finite list
of tags active at the frequencies p^s u, before applying any cutoffs. -/
def contactSum (D : Data p E ι 1) (u : ℝ) : ℝ :=
  letI := (aligned_finite D u).fintype
  unordered (slots D u) (orders D u) (fun i => (Fintype.equivFin (aligned D u) i).val)

theorem point_contact (D : Data p E ι 1) (hone : ∀ i j, D.b i j = 1) (u : ℝ) :
    cost D (LinearEquiv.refl _ _) 0 u = contactSum D u := by
  let := (aligned_finite D u).fintype
  rw [cost_pairs D hone]
  unfold contactSum pairCost
  apply Eq.symm
  exact unordered_eq _ _ _ (Fin.val_injective.comp (Fintype.equivFin _).injective)

/-- The scalar case of Spectral 6.18(a), on the actual lists arising
from original Galois labels and their measurable activity sets. -/
theorem scalar_volume (D : Tagged E ι 1) (g : Fontaine.Branch p E)
    (hone : ∀ i j, D.b i j = 1) (a : ℝ) (ha : 0 < a) :
    let X := realize D g
    let I := Set.Ico a (p.val*a)
    let F : Coordinates p E 1 := LinearEquiv.refl _ _
    IntegrableOn (fun u => cost X F 0 u / u^2) I ∧
    IntegrableOn (fun u => contactSum X u / u^2) I ∧
    (∫ u in I, cost X F 0 u / u^2) = ∫ u in I, contactSum X u / u^2 := by
  let X := realize D g
  let F : Coordinates p E 1 := LinearEquiv.refl _ _
  have he : cost X F 0 = contactSum X := funext (point_contact X hone)
  have hi := cost_integrable X F 0 a (p.val*a) ha
  exact ⟨hi,he ▸ hi,by rw [show cost (realize D g) (LinearEquiv.refl _ _) 0 =
    contactSum (realize D g) from he]⟩

end
end Erdos366.Embedding
