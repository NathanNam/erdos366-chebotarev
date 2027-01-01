import SK199Boxes
import SK183Budgets
import SK183BandAway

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

def quadBox221 (Q : Quad E) (a b : ℝ) : Box E :=
  ⟨![![Q.a,Q.b],![Q.c,Q.d]], ![a,b]⟩

def weighted221 (p : Nat.Primes) (v : PPlace E p.val) (s ρ : ℝ) : Box E :=
  let w := (T p v).w * Real.log p.val
  quadBox221 (flagPair199 T p v σ)
    (s * min (w/2) (ρ*(w/2))) (s * min (-w/2) (ρ*(-w/2)))

def order221 (D : Mesh) (m : ℕ) : ℕ :=
  markOrder ℚ 1 ((D.z m + D.z (m+1))/2)

def pole221 (p : Nat.Primes) (v : PPlace E p.val) (m : ℕ) : Box E :=
  quadBox221 (lambda199 d σ ((frob v.val)⁻¹ * σ))
    ((order221 D m : ℝ) * Real.log p.val) 0

def atPlace221 (s ρ : ℝ) (p : Nat.Primes) (v : PPlace E p.val) : Box E :=
  if (T p v).w ≠ 0 then weighted221 T σ p v s ρ
  else if h : ∃ m, ShortRows.resonant D s ρ p m then pole221 d D σ p v h.choose
  else Box.std

def boxes221 (s ρ : ℝ) (v : FinPlace E) : Box E :=
  atPlace221 d T D σ s ρ v.resPrime ⟨v,rfl⟩

omit [IsGalois ℚ E] in
theorem boxes_eq221 (s ρ : ℝ) (p : Nat.Primes) (v : PPlace E p.val) :
    boxes221 d T D σ s ρ v.val = atPlace221 d T D σ s ρ p v := by
  rcases p with ⟨p,hp⟩
  rcases v with ⟨v,hv⟩
  change v.resPrime.val = p at hv
  subst p
  rfl

omit [IsGalois ℚ E] in
theorem pole_eq221 {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    {p : Nat.Primes} (v : PPlace E p.val) (hw : (T p v).w = 0)
    {m : ℕ} (hm : ShortRows.resonant D s ρ p m) :
    atPlace221 d T D σ s ρ p v = pole221 d D σ p v m := by
  have he : ∃ k, ShortRows.resonant D s ρ p k := ⟨m, hm⟩
  rw [atPlace221,ite_eq_right (not_not.mpr hw),dite_eq_left he,resonantUnique183 D hs hρ he.choose_spec hm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.quadBox221
#print axioms Erdos366.Skeleton.Neutral.weighted221
#print axioms Erdos366.Skeleton.Neutral.order221
#print axioms Erdos366.Skeleton.Neutral.pole221
#print axioms Erdos366.Skeleton.Neutral.atPlace221
#print axioms Erdos366.Skeleton.Neutral.boxes221
#print axioms Erdos366.Skeleton.Neutral.boxes_eq221
#print axioms Erdos366.Skeleton.Neutral.pole_eq221
