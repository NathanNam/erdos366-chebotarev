import SK1499Debt
import SK1499Rows
import SK1498End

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

open WindowPrice
variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
  (M : Rows d) (h : Fin (Count d) → ℝ)

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

def bkg1500 (i : Alphabet d) : Test E (small1499 d p e i) :=
  ∑ j, atomPull1499 d p e i j
    (tapped d p (e.symm (i,j)).1 (e.symm (i,j)).2)

def signals1500 (u : Alphabet d × J → ℝ) (i : Alphabet d) : Test E (small1499 d p e i) :=
  (∑ j, atomPull1499 d p e i j
    (pieceTap228 d p (modulus pr l) ((G:ℝ)^250) (e.symm (i,j)).1 (e.symm (i,j)).2)) +
  localRows1499 d p e g u i +
  ∑ j, atomPull1499 d p e i j (pieceMarkers228 d p (e.symm (i,j)).1 (e.symm (i,j)).2)

def marks1500 (i : Alphabet d) :=
  ∑ j, (capWindows d p p.κ₀ p.pos (now d p (e.symm (i,j)).2) +
    capWindows d p 1 one_pos (p.old (e.symm (i,j)).1)) * batch G

def prefix1500 (E : Type) [Field E] [NumberField E] (pr : Finset Nat.Primes) (l G : ℕ) :=
  (Module.finrank ℚ E : ℝ) * Real.log (modulus pr l) * (G:ℝ)^250

omit [IsGalois ℚ E] in
include e in
theorem equalSize1500 : p.A = Fintype.card J := by
  have hn : 0 < Fintype.card (Alphabet d) :=
    Fintype.card_pos_iff.mpr ⟨reserveCol187 d⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,mul_comm p.A] at h
  exact Nat.eq_of_mul_eq_mul_left hn h

omit [IsGalois ℚ E] in
theorem sumBkg1500 (i : Alphabet d) :
    sys.C.cost (bkg1500 d p e i) = ∑ j, sys.C.cost (tapped d p (e.symm (i,j)).1 (e.symm (i,j)).2) :=
  sys.C_transfer.cost_pi (X := fun j => (atom1499 d p e i j).Ω)
    (A := fun j => (atom1499 d p e i j).env)
    (fun j => tapped d p (e.symm (i,j)).1 (e.symm (i,j)).2)

omit [IsGalois ℚ E] in
theorem offsets1500 (i : Alphabet d) :
    groupDebt1499 d p e sys pr l i =
      sys.C.cost (bkg1500 d p e i) + marks1500 d p e i +
      normalizer (XZ d p) * prefix1500 E pr l G := by
  rw [sumBkg1500]
  simp only [groupDebt1499,localCap228,add_mul,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,marks1500,prefix1500]
  change _ = _ + (p.A:ℝ) * batch G * p.out.mass * _
  simp only [show (p.A:ℝ) = (Fintype.card J:ℝ) from congrArg Nat.cast (equalSize1500 d p e)]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bkg1500
#print axioms Erdos366.Skeleton.Neutral.signals1500
#print axioms Erdos366.Skeleton.Neutral.marks1500
#print axioms Erdos366.Skeleton.Neutral.prefix1500
#print axioms Erdos366.Skeleton.Neutral.equalSize1500
#print axioms Erdos366.Skeleton.Neutral.sumBkg1500
#print axioms Erdos366.Skeleton.Neutral.offsets1500
