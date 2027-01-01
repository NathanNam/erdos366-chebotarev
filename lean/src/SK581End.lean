import SK560End
import ComponentOrbit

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


variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

variable (A : Gal(K/ℚ) → Prop) (h : ∀ (φ : K →+* ℂ) g, A (partner φ g) ↔ ¬ A g)

set_option maxHeartbeats 2000000

theorem halves581 {w : K} {M : ℕ} (hM : 0 < M) (hw : w^M = 1)
    (hne : w ≠ w⁻¹) : ∃ S : Gal(K/ℚ) → Prop, ∀ (φ : K →+* ℂ) g, S (partner φ g) ↔ ¬ S g := by
  let _ := linearOrderOfSTO (WellOrderingRel (α:=K))
  refine ⟨fun g => g w < (g w)⁻¹, fun φ g => ?_⟩
  have ne : g w ≠ (g w)⁻¹ := by rw [← map_inv₀]; exact fun he => hne (g.injective he)
  change (partner φ g) w < ((partner φ g) w)⁻¹ ↔ ¬ g w < (g w)⁻¹
  rw [Component.partner_root hM hw,inv_inv,not_lt]
  exact lt_iff_le_and_ne.trans ⟨fun a => a.1,fun a => ⟨a,Ne.symm ne⟩⟩

def labels581 (τ : K →+* ℂ) (z : Fin 2 × (Subtype A)) : Gal(K/ℚ) :=
  if z.1 = 0 then z.2.val else partner τ z.2.val

include h in
theorem cover581 (τ : K →+* ℂ) : Function.Bijective (labels581 A τ) := by
  have hn (g : (Subtype A)) : ¬ A (partner τ g.val) := fun a => (h τ _).mp a g.prop
  constructor
  · rintro ⟨i,g⟩ ⟨j,k⟩ he
    fin_cases i <;> fin_cases j
    · change g.val = k.val at he
      exact Prod.ext rfl (Subtype.ext he)
    · change g.val = partner τ k.val at he
      exact False.elim (hn k (he ▸ g.prop))
    · change partner τ g.val = k.val at he
      exact False.elim (hn g (he.symm ▸ k.prop))
    · change partner τ g.val = partner τ k.val at he
      exact Prod.ext rfl (Subtype.ext ((partner_involutive τ).injective he))
  · intro g
    by_cases hg : A g
    · exact ⟨(0,⟨g,hg⟩),rfl⟩
    · exact ⟨(1,⟨partner τ g,(h τ g).mpr hg⟩),partner_involutive τ g⟩

def swap581 (τ φ : K →+* ℂ) : Equiv.Perm (Subtype A) where
  toFun g := ⟨partner τ (partner φ g.val),
    (h τ _).mpr fun a => (h φ _).mp a g.prop⟩
  invFun g := ⟨partner φ (partner τ g.val),
    (h φ _).mpr fun a => (h τ _).mp a g.prop⟩
  left_inv _ := Subtype.ext ((congrArg (partner φ) (partner_involutive τ _)).trans (partner_involutive φ _))
  right_inv _ := Subtype.ext ((congrArg (partner τ) (partner_involutive φ _)).trans (partner_involutive τ _))

def pairs581 (τ : K →+* ℂ) (v : InfinitePlace K) (i : Fin 2) : Equiv.Perm (Subtype A) :=
  if i = 0 then Equiv.refl _ else swap581 A h τ v.embedding

theorem match581 (τ : K →+* ℂ) (v : InfinitePlace K) (k : (Subtype A)) :
    labels581 A τ (1,pairs581 A h τ v 1 k) =
      partner v.embedding (labels581 A τ (0,pairs581 A h τ v 0 k)) :=
  partner_involutive τ (partner v.embedding k.val)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.halves581
#print axioms Erdos366.Skeleton.Neutral.labels581
#print axioms Erdos366.Skeleton.Neutral.cover581
#print axioms Erdos366.Skeleton.Neutral.swap581
#print axioms Erdos366.Skeleton.Neutral.pairs581
#print axioms Erdos366.Skeleton.Neutral.match581
