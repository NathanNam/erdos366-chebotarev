import FlagUnitary
import FlagTriangle

/-! The original flag row after both changes of coordinates. -/
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]



open Matrix

omit [Fintype S] in
theorem symCol_mul (a b c d e f g h : ℂ) (w : Coord n S → ℂ) :
    symCol a b c d (symCol e f g h w) =
      symCol (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) w := by
  funext j
  cases j with
  | inr s => rfl
  | inl i =>
    let x : Fin (n+1) → ℂ := fun j => w (.inl j)
    change (powerMatrix n a b c d *ᵥ (powerMatrix n e f g h *ᵥ x)) i =
      (powerMatrix n (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) *ᵥ x) i
    rw [mulVec_mulVec,powerMatrix_mul]

omit [Fintype S] in
theorem symCol_one (w : Coord n S → ℂ) : symCol 1 0 0 1 w = w := by
  funext j
  cases j with
  | inr s => rfl
  | inl i =>
    have h : powerMatrix n (1:ℂ) 0 0 1 = 1 := by
      ext i j
      simp [powerMatrix,entry_one,Matrix.one_apply,Fin.ext_iff]
    change (powerMatrix n (1:ℂ) 0 0 1 *ᵥ (fun j => w (.inl j))) i = _
    rw [h, one_mulVec]

abbrev flagFrame (f : Fontaine93.Flag) (l : ℝ) (z u₁ u₂ v₁ v₂ : ℂ) :=
  Global366.GainLink.Adapted (hexA f.i f.j) (hexB f.j) (hexA f.k f.l) (hexB f.l)
    l z u₁ u₂ v₁ v₂

def turn (u₁ u₂ v₁ v₂ : ℂ) (w : Coord n S → ℂ) :=
  symCol u₁ u₂ v₁ v₂ (unhexCol w)

def back (u₁ u₂ v₁ v₂ : ℂ) (w : Coord n S → ℂ) :=
  hexCol (symCol v₂ (-u₂) (-v₁) u₁ w)

variable {f : Fontaine93.Flag} {l : ℝ} {z u₁ u₂ v₁ v₂ : ℂ}

omit [Fintype S] in
theorem turn_back (h : flagFrame f l z u₁ u₂ v₁ v₂) (w : Coord n S → ℂ) :
    turn u₁ u₂ v₁ v₂ (back u₁ u₂ v₁ v₂ w) = w := by
  rw [turn,back,unhex_hex,symCol_mul,show u₁*v₂+u₂*(-v₁)=1 by linear_combination h.det,
    show u₁*(-u₂)+u₂*u₁=0 by ring, show v₁*v₂+v₂*(-v₁)=0 by ring,
    show v₁*(-u₂)+v₂*u₁=1 by linear_combination h.det,symCol_one]

theorem flag_dot (h : flagFrame f l z u₁ u₂ v₁ v₂)
    (w : Coord n S → ℂ) (j : Fin (n+1)) :
    (∑ k, flagRow f j k * w k) =
      symCol l 0 z (l:ℂ)⁻¹ (turn u₁ u₂ v₁ v₂ w) (.inl j) := by
  have e (a b : ℂ) : a*hexA 1 0 + b*hexA 0 1 = hexA a b := by unfold hexA; ring
  have g (a b : ℂ) : a*hexB 0 + b*hexB 1 = hexB b := by unfold hexB; ring
  have q : (∑ k, flagRow f j k * w k) =
      symCol f.i f.j f.k f.l w (.inl j) := by
    simp [Fintype.sum_sum_type,flagRow,symCol]
  rw [q,← hex_unhex w,turn,unhex_hex]
  unfold hexCol
  rw [symCol_mul,e,e,g,g,symCol_mul,zero_mul,zero_mul,add_zero,add_zero,
    h.first.1,h.first.2,h.second.1,h.second.2]

theorem turn_metric (h : flagFrame f l z u₁ u₂ v₁ v₂) (w : Coord n S → ℂ) :
    dualSquare (turn u₁ u₂ v₁ v₂ w) = qHex w :=
  adapted_unitary h _

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.symCol_mul
#print axioms Erdos366.GraphFit.turn_back
#print axioms Erdos366.GraphFit.flag_dot
#print axioms Erdos366.GraphFit.turn_metric
