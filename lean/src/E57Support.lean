import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Basic.Real.Basic

namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open MvPolynomial
variable {ι n R : Type} [CommRing R]

/-- Every surviving monomial meets a prescribed condition. -/
def Fits (p : (ι →₀ ℕ) → Prop) (P : MvPolynomial ι R) : Prop :=
  ∀ m ∈ P.support, p m

/-- Allowed terms in the transmission correction after subtracting
the diagonal in Spectral 4376–4402. The pair may use one label twice. -/
def Trans (e : n → ι) (l : n → ℝ) (k i : n) (m : ι →₀ ℕ) : Prop :=
  (∃ r, l k ≤ l r ∧ l i ≤ l r ∧ (k = i → l i < l r) ∧ m = Finsupp.single (e r) 1) ∨
  (∃ r t, l k ≤ l r ∧ l i ≤ l t ∧ Finsupp.single (e r) 1 + Finsupp.single (e t) 1 ≤ m)

/-- The local corrections keep a factor from the leftmost rotation. -/
def Local (e : n → ι) (l : n → ℝ) (k : n) (m : ι →₀ ℕ) : Prop :=
  ∃ r, l k ≤ l r ∧ Finsupp.single (e r) 1 ≤ m

theorem fits_zero (p : (ι →₀ ℕ) → Prop) : Fits p (0 : MvPolynomial ι R) := by
  simp [Fits]

theorem fits_add {p : (ι →₀ ℕ) → Prop} {P Q : MvPolynomial ι R}
    (hP : Fits p P) (hQ : Fits p Q) : Fits p (P + Q) := by
  classical
  intro m hm
  exact (Finset.mem_union.mp (support_add hm)).elim (hP m) (hQ m)

theorem fits_sum {p : (ι →₀ ℕ) → Prop} {α : Type} {s : Finset α} {f : α → MvPolynomial ι R}
    (h : ∀ a ∈ s, Fits p (f a)) : Fits p (∑ a ∈ s, f a) := by
  classical
  intro m hm
  obtain ⟨a,ha,hma⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact h a ha m hma

variable (e : n → ι) (l : n → ℝ)

theorem fits_linear (k i r : n) (a : R) (hk : l k ≤ l r) (hi : l i ≤ l r)
    (hd : k = i → l i < l r) :
    Fits (Trans e l k i) (C a * X (e r)) := by
  classical
  intro m hm
  rw [support_mul_X,support_C] at hm
  refine Or.inl ⟨r,hk,hi,hd,?_⟩
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hm
  have h0 : s = 0 := by split at hs <;> simp_all
  rw [addRightEmbedding_apply,h0,zero_add]

theorem fits_pair (k i r t : n) (P : MvPolynomial ι R)
    (hk : l k ≤ l r) (hi : l i ≤ l t) :
    Fits (Trans e l k i) (X (e r) * X (e t) * P) := by
  intro m hm
  rw [mul_assoc,support_X_mul,support_X_mul] at hm
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hm
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hs
  refine Or.inr ⟨r,t,hk,hi,?_⟩
  rw [addLeftEmbedding_apply,addLeftEmbedding_apply,← add_assoc]
  exact le_self_add

theorem fits_local (k r : n) (P : MvPolynomial ι R) (hk : l k ≤ l r) :
    Fits (Local e l k) (X (e r) * P) := by
  intro m hm
  rw [support_X_mul] at hm
  obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hm
  refine ⟨r,hk,?_⟩
  rw [addLeftEmbedding_apply]
  exact le_self_add

end
end Erdos366.Edge
