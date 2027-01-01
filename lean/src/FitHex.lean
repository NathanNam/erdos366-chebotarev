import FitSquare

/-! The dual hexagonal coordinates in the original graph columns. -/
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
open scoped ComplexConjugate

variable {n : ℕ} {S : Type}

def symCol (a b c d : ℂ) (w : Coord n S → ℂ) : Coord n S → ℂ :=
  Sum.elim (fun i => ∑ j : Fin (n+1), entry n i.val j.val a b c d * w (.inl j))
    (fun s => w (.inr s))

def hexCol (w : Coord n S → ℂ) : Coord n S → ℂ :=
  symCol (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1) w

def unhexCol (w : Coord n S → ℂ) : Coord n S → ℂ :=
  symCol (hexB 1) (-hexB 0) (-hexA 0 1) (hexA 1 0) w

private theorem symCol_comp (a b c d e f g h : ℂ)
    (ha : a*e+b*g = 1) (hb : a*f+b*h = 0) (hc : c*e+d*g = 0) (hd : c*f+d*h = 1)
    (w : Coord n S → ℂ) : symCol a b c d (symCol e f g h w) = w := by
  funext k
  cases k with
  | inr s => rfl
  | inl i =>
    simp only [symCol,Sum.elim_inl, mul_sum, ← mul_assoc]
    rw [sum_comm]
    have eq (l : Fin (n+1)) : (∑ j : Fin (n+1), entry n i.val j.val a b c d *
        entry n j.val l.val e f g h) = if i = l then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => entry n i.val j a b c d *
        entry n j l.val e f g h) (n+1),
        inverse_sum n i.val l.val a b c d e f g h (Nat.lt_succ_iff.mp i.isLt) ha hb hc hd]
      by_cases hil : i = l
      · subst l
        simp
      · simp [hil,show i.val ≠ l.val from fun h => hil (Fin.ext h)]
    simp_rw [← sum_mul, eq]
    simp

private theorem det_hex : hexA 1 0 * hexB 1 - hexB 0 * hexA 0 1 = 1 := by
  rw [hex_det]
  norm_num

theorem unhex_hex (w : Coord n S → ℂ) : unhexCol (hexCol w) = w := by
  unfold hexCol unhexCol
  apply symCol_comp
  · linear_combination det_hex
  · ring
  · ring
  · linear_combination det_hex

theorem hex_unhex (w : Coord n S → ℂ) : hexCol (unhexCol w) = w := by
  unfold hexCol unhexCol
  apply symCol_comp
  · linear_combination det_hex
  · ring
  · ring
  · linear_combination det_hex

def unhexRows : Coord n S → Coord n S → ℂ :=
  Sum.elim (fun i => Sum.elim
    (fun j => entry n i.val j.val (hexB 1) (-hexB 0) (-hexA 0 1) (hexA 1 0)) (fun _ => 0))
    (fun s => Sum.elim (fun _ => 0) (fun t => if s = t then 1 else 0))

theorem unhex_apply [Fintype S] (w : Coord n S → ℂ) (i : Coord n S) :
    unhexCol w i = ∑ j, unhexRows i j * w j := by
  cases i <;> simp [unhexCol,symCol,unhexRows,Fintype.sum_sum_type]

theorem conj_unhexRows (i j : Coord n S) : conj (unhexRows i j) = unhexRows i j := by
  cases i <;> cases j <;>
    simp [unhexRows,entry_map,hexA,hexB,apply_ite,map_ofNat]

theorem conj_unhexCol [Fintype S] (w : Coord n S → ℂ) (i : Coord n S) :
    conj (unhexCol w i) = unhexCol (fun j => conj (w j)) i := by
  simp only [unhex_apply,map_sum,map_mul,conj_unhexRows]

variable {F : Type} [Field F] [NumberField F] {x y : F}
  {P L : Type} [Fintype P] [Fintype S] [Fintype L]
  (d : Presentation x y P S L n)

theorem eval_hex (τ : F →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) (i : P) :
    (∑ j, τ (d.rows.packetRows i j) * hexCol w j) = evalRow d.rows τ w i := by
  simp only [evalRow,Fintype.sum_sum_type,hexCol,symCol,euclideanRow,
    Sum.elim_inl,Sum.elim_inr,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem hex_limit (τ : F →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) :
    0 ≤ dualSquare w - ∑ i ∈ d.positiveMass,
      d.Λ⁻¹^2 * ‖∑ j, τ (d.rows.packetRows i j) * hexCol w j‖^2 := by
  simp_rw [eval_hex]
  exact sub_nonneg.mpr ((d.positive_bound _ (weighted_of_operator d.rows d.bound)).2.2 τ w)

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.unhex_hex
#print axioms Erdos366.GraphFit.hex_unhex
#print axioms Erdos366.GraphFit.unhex_apply
#print axioms Erdos366.GraphFit.conj_unhexRows
#print axioms Erdos366.GraphFit.conj_unhexCol
#print axioms Erdos366.GraphFit.eval_hex
#print axioms Erdos366.GraphFit.hex_limit

