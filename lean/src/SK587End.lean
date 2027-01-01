import SK580End
import SK581End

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
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

variable (S : Gal(K/ℚ) → Prop) (h : ∀ (φ : K →+* ℂ) g, S (partner φ g) ↔ ¬ S g)

set_option maxHeartbeats 2300000

include h in
theorem side587 (τ : K →+* ℂ) (i : Fin 2) (k : (Subtype S)) :
    (if S (labels581 S τ (i,k)) then (0:Fin 2) else 1) = i := by
  fin_cases i
  · exact ite_eq_left k.prop
  · exact ite_eq_right (fun he => (h τ _).mp he k.prop)

theorem pair587 (τ : K →+* ℂ) (v : InfinitePlace K) (i : Fin 2) (k : (Subtype S)) :
    labels581 S τ (partner431 i,pairs581 S h τ v (partner431 i) k) =
      partner v.embedding (labels581 S τ (i,pairs581 S h τ v i k)) := by
  fin_cases i
  · exact match581 S h τ v k
  · exact ((congrArg (partner v.embedding) (match581 S h τ v k)).trans
      (partner_involutive v.embedding _)).symm

include h in
theorem count587 (τ : K →+* ℂ) :
    2 * Fintype.card (Subtype S) = Fintype.card Gal(K/ℚ) := by
  have z := Fintype.card_congr (Equiv.ofBijective _ (cover581 S h τ))
  rwa [Fintype.card_prod,Fintype.card_fin] at z

def index587 (τ : K →+* ℂ) (J : Type) : (Fin 2 × (Subtype S) × J) ≃ (Gal(K/ℚ) × J) :=
  (Equiv.prodAssoc (Fin 2) (Subtype S) J).symm.trans
    (Equiv.prodCongr (Equiv.ofBijective _ (cover581 S h τ)) (Equiv.refl J))

def perm587 (τ : K →+* ℂ) (J : Type) (v : InfinitePlace K) (i : Fin 2) :
    Equiv.Perm ((Subtype S) × J) :=
  Equiv.prodCongr (pairs581 S h τ v i) (Equiv.refl J)

theorem pairedIndex587 (τ : K →+* ℂ) {J : Type} (v : InfinitePlace K)
    (s : Fin 2 × (Subtype S) × J) :
    index587 S h τ J (turn580 (perm587 S h τ J v) (partner536 s)) =
      (partner v.embedding (index587 S h τ J (turn580 (perm587 S h τ J v) s)).1, s.2.2) :=
  Prod.ext (pair587 S h τ v s.1 s.2.1) rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.side587
#print axioms Erdos366.Skeleton.Neutral.pair587
#print axioms Erdos366.Skeleton.Neutral.count587
#print axioms Erdos366.Skeleton.Neutral.index587
#print axioms Erdos366.Skeleton.Neutral.perm587
#print axioms Erdos366.Skeleton.Neutral.pairedIndex587
