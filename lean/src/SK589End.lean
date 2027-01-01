import SK581End
import SK286End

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


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
variable (p : Plan d G)
  (s : Gal(E/ℚ) → Prop) (z : Gal(E/ℚ) → L × Gal(E/ℚ) × Band)
  (h : ∀ (φ : E →+* ℂ) g, s (partner φ g) ↔ ¬ s g)
  (hz : ∀ g, (z g).2.1 = g)


include h in
theorem split589 (φ : E →+* ℂ) (f : Gal(E/ℚ) → ℝ)
    (a b : ℝ) (ha : ∀ g, s g → f g = a) (hb : ∀ g, ¬s g → f g = b) :
    (∑ g, f g) = (Fintype.card Gal(E/ℚ) : ℝ)/2 * (a+b) := by
  have ht (g) : f g + f (partner φ g) = a+b := by
    by_cases hg : s g
    · rw [ha g hg,hb _ (fun H => (h φ g).mp H hg)]
    · rw [hb g hg,ha _ ((h φ g).mpr hg), add_comm]
  have e : (∑ g, (f g + f (partner φ g))) = ∑ _ : Gal(E/ℚ), (a+b) :=
    sum_congr rfl fun g _ => ht g
  have hh : (∑ g, f (partner φ g)) = ∑ g, f g :=
    Fintype.sum_equiv (Equiv.ofBijective _ (partner_involutive φ).bijective) _ _ fun _ => rfl
  rw [sum_add_distrib,hh,sum_const,card_univ,nsmul_eq_mul] at e
  linarith

omit [IsGalois ℚ E] [Fintype L] in
include hz in
theorem image589 (f : L × Gal(E/ℚ) × Band → ℝ) :
    (∑ a ∈ (Finset.univ.image z), f a) = ∑ g, f (z g) :=
  sum_image fun a _ b _ he => (hz a).symm.trans ((congrArg (fun u : L × Gal(E/ℚ) × Band => u.2.1) he).trans (hz b))

include h hz in
theorem cross589 (φ : E →+* ℂ) (g : Gal(E/ℚ)) :
    (∑ w ∈ (Finset.univ.image z),
      let D := reciprocal d p (z g)
      let F := reciprocal d p w
      if z g = w then 0 else if (z g).2.1 = w.2.1 then rawBetween D F
      else if (z g).2.1 = partner φ w.2.1 then rawBetween D (-F.2,-F.1) else 0) =
      rawBetween (reciprocal d p (z g))
        (-(reciprocal d p (z (partner φ g))).2,-(reciprocal d p (z (partner φ g))).1) := by
  rw [image589 z hz,Finset.sum_eq_single_of_mem (partner φ g) (mem_univ _)]
  · have hn : g ≠ partner φ g := by
      intro he
      have hh := h φ g
      rw [← he] at hh
      tauto
    have he : z g ≠ z (partner φ g) := by
      intro eq
      apply hn
      exact (hz g).symm.trans ((congrArg (fun u : L × Gal(E/ℚ) × Band => u.2.1) eq).trans (hz _))
    dsimp only
    rw [ite_eq_right he,hz,hz,ite_eq_right hn,partner_involutive,ite_eq_left rfl]
  · intro a _ ha
    have hne : g ≠ partner φ a := by
      intro he
      apply ha
      rw [he,partner_involutive]
    by_cases he : g = a
    · subst a
      simp
    · simp only [hz,ite_eq_right he,ite_eq_right hne,ite_self]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split589
#print axioms Erdos366.Skeleton.Neutral.image589
#print axioms Erdos366.Skeleton.Neutral.cross589
