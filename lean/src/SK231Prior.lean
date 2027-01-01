import SK228End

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
open WindowPrice
variable {C : Type} [Fintype C] (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

omit [IsGalois ℚ E] in
theorem atZero231 (l : ℕ) (a : Fin p.A) (c : Alphabet d) :
    bill228 d p sys pr l a c (sys.C.cost (piecePrior228 d p pr l a c)) =
      pieceNet228 d p sys pr l 0 a c := by
  have he : sys.C.cost (piece228 d p pr l 0 a c) = sys.C.cost (piecePrior228 d p pr l a c) := by
    apply sys.C_transfer.cost_congr
    intro Z
    simp only [piece228,pieceTap228,Test.read_add,Test.read_sum,Test.read_tap,
      Tap.read_zero,Finset.sup_bot,sup_bot_eq]
  rw [pieceNet228,he]

omit [IsGalois ℚ E] in
theorem prior231 (l m : ℕ) (hg : 0 < G) (hc : Fintype.card C ≤ G)
    (hp : ∀ a c, |pieceNet228 d p sys pr l 0 a c| ≤ tiny (m+1) G) :
    |priorError d p sys pr l j| ≤ tiny m G := by
  have hi : 0 < (G:ℝ) := Nat.cast_pos.mpr hg
  have he : ∀ a c, |pieceNet228 d p sys pr l 0 a (j c) - 0 * (0:ℝ)| ≤ tiny (m+1) G := by
    simpa only [zero_mul,sub_zero] using fun a c => hp a (j c)
  have hh := average228 (fun a c => pieceNet228 d p sys pr l 0 a (j c)) (fun _ _ => 0)
    0 _ (by rw [Fintype.card_fin];exact p.many) he
  simp only [Fintype.card_fin,zero_mul,sub_zero] at hh
  rw [priorAt228]
  simp only [atZero231]
  refine hh.trans ?_
  calc
    _ ≤ (G:ℝ) * tiny (m+1) G := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hc) (by unfold tiny;positivity)
    _ = _ := by rw [tiny,tiny,pow_succ];field_simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.atZero231
#print axioms Erdos366.Skeleton.Neutral.prior231
