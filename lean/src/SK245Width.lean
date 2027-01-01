import SK229End
import SK212End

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


variable (p : Plan d G) {C : Type} [Fintype C] (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ) (D₀ : ℝ)

/-- Count reserve positions in the retained list. Repeated letters
still occupy separate positions. -/
def reserves245 : Finset C :=
  Finset.univ.filter (fun c => ∃ z : Current d, j c = .inr (.inr z))

omit [IsGalois ℚ E] in
theorem positionWidth245 (a : Fin p.A) :
    (∑ c : C, chargeWidth228 d p pr l D₀ a (j c)) =
      (Fintype.card C : ℝ) * Module.finrank ℚ E *
        (p.width a - Real.log (modulus pr l)) -
      ((reserves245 d j).card : ℝ) * Module.finrank ℚ E * D₀ := by
  have hc (c : C) : chargeWidth228 d p pr l D₀ a (j c) =
      (Module.finrank ℚ E : ℝ) * (p.width a - Real.log (modulus pr l)) -
      (if c ∈ reserves245 d j then (Module.finrank ℚ E : ℝ) * D₀ else 0) := by
    rcases h : j c with z | z | z
    · simp [chargeWidth228, reserves245, h]
    · simp [chargeWidth228, reserves245, h]
    · have hm : c ∈ reserves245 d j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,h⟩
      rw [ite_eq_left hm]
      simp only [chargeWidth228, Sum.elim_inr]
      ring
  simp_rw [hc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [IsGalois ℚ E] in
/-- The normalized width of a sublist uses its own reserve count. -/
theorem width245 :
    (∑ a : Fin p.A, ∑ c : C, chargeWidth228 d p pr l D₀ a (j c)) / (p.A : ℝ) =
      shiftSlope187 (restrictTo d p j) pr l (reserves245 d j).card D₀ := by
  have hA : (p.A : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.many).ne'
  simp only [positionWidth245, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    shiftSlope187, fee]
  change _ = (Fintype.card C : ℝ) *
    ((Module.finrank ℚ E : ℝ) * ((∑ a, p.width a) / p.A - Real.log (modulus pr l))) -
      ((reserves245 d j).card : ℝ) * Module.finrank ℚ E * D₀
  field_simp

omit [IsGalois ℚ E] in
/-- A common depth on the retained identity matrix has a total error
bounded by the number of retained positions times the packet error. -/
theorem uniform245 (t e : ℝ)
    (hpacket : ∀ a c, |pieceNet228 d p sys pr l t a (j c) -
      t * chargeWidth228 d p pr l D₀ a (j c)| ≤ e) :
    |value228 (restrictTo d p j) sys pr l (1 : Matrix C C (𝓞 E)) (debit228 d p j sys pr l)
      (fun _ => t) - t * shiftSlope187 (restrictTo d p j) pr l (reserves245 d j).card D₀| ≤
      Fintype.card C * e := by
  have hm : Function.Injective (1 : Matrix C C (𝓞 E)).mulVec := by
    intro u v huv
    simpa only [Matrix.one_mulVec] using huv
  have h := average228 (fun a c => pieceNet228 d p sys pr l t a (j c))
    (fun a c => chargeWidth228 d p pr l D₀ a (j c)) t e
    (by rw [Fintype.card_fin]; exact p.many) hpacket
  rw [Fintype.card_fin,width245] at h
  rw [priceAt228 d p j sys pr l _ hm t]
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserves245
#print axioms Erdos366.Skeleton.Neutral.positionWidth245
#print axioms Erdos366.Skeleton.Neutral.width245
#print axioms Erdos366.Skeleton.Neutral.uniform245
