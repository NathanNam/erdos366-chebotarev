import SK199Lift

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.SymStep

/-- In an expansion with integral remainders we discard all terms of
order zero. The value of the requested test row at those indices may be
arbitrary. This covers the zero-multiplicity part of Spectral 8.6. -/
theorem discard199 {m : ℕ} {K : Type} [Field K] (φ : AbsoluteValue K ℝ)
    (hφ : IsNonarchimedean φ) (p : K) (hp : p ≠ 0)
    (q : Fin (m+1) → ℕ) (C : Fin (m+1) → K)
    (X Y : Fin (m+1) → Fin (m+1) → K)
    (hc : ∀ l, φ (p^(q l)*C l) ≤ 1)
    (h0 : ∀ l, q l = 0 → ∀ j, φ (X l j) ≤ 1)
    (h1 : ∀ l, 0 < q l → ∀ j, X l j = Y l j) :
    ∃ z : Fin (m+1) → K, (∀ l, φ (z l) ≤ 1) ∧ ∀ j : Fin (m+1),
      φ ((∑ l, C l * X l j) -
        ∑ l, if q l = 0 then 0 else z l * Y l j / p^(q l)) ≤ 1 := by
  refine ⟨fun l => p^(q l) * C l,hc,fun j => ?_⟩
  rw [← Finset.sum_sub_distrib]
  apply (hφ.apply_sum_le_sup Finset.univ_nonempty).trans
  rw [Finset.sup'_le_iff]
  intro i _
  by_cases hi : q i = 0
  · rw [ite_eq_left hi,sub_zero,map_mul]
    have ha := hc i
    rw [hi,pow_zero,one_mul] at ha
    exact (mul_le_of_le_one_right (φ.nonneg _) (h0 i hi j)).trans ha
  rw [ite_eq_right hi,h1 i (Nat.pos_of_ne_zero hi) j,mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero (q i) hp),sub_self,map_zero]
  exact zero_le_one

/-- The local coefficients are computed in the rank-two basis before
taking degree n. All three indices retain the first-coordinate convention. -/
theorem liftMatch199 {K : Type} [Field K] (φ : AbsoluteValue K ℝ) (hφ : IsNonarchimedean φ)
    (p : K) (hp : p ≠ 0) (u : K) (P Q : Quad K)
    (q : Fin (n+1) → ℕ) (Y : Fin (n+1) → Fin (n+1) → K)
    (i : Fin (n+1))
    (hc : ∀ l, φ (p^(q l) * lift199 n u P i l) ≤ 1)
    (h0 : ∀ l, q l = 0 → ∀ j : Fin (n+1), φ (entry n l.val j.val Q.a Q.b Q.c Q.d) ≤ 1)
    (h1 : ∀ l, 0 < q l → ∀ j : Fin (n+1), entry n l.val j.val Q.a Q.b Q.c Q.d = Y l j) :
    ∃ z : Fin (n+1) → K, (∀ l, φ (z l) ≤ 1) ∧ ∀ j : Fin (n+1),
      φ (lift199 n u (compose199 P Q) i j -
        ∑ l, if q l = 0 then 0 else z l * Y l j / p^(q l)) ≤ 1 := by
  simp only [liftSum199]
  exact discard199 φ hφ p hp q (lift199 n u P i)
    (fun l j => entry n l.val j.val Q.a Q.b Q.c Q.d) Y hc h0 h1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.discard199
#print axioms Erdos366.Skeleton.Neutral.liftMatch199
