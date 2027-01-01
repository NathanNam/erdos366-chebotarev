import SK262End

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


omit [IsGalois ℚ E] in
/-- The normalized slope is bounded below by the minimum width
after paying the reserve debit on every retained position. -/
theorem bound264 {C : Type} [Fintype C] [Nonempty C] (p : Plan d G)
    (j : C → Alphabet d) (pr : Finset Nat.Primes) (l : ℕ) (D₀ V U B : ℝ)
    (hD : 0 ≤ D₀) (hVU : V ≤ U) (hB : 0 ≤ B) (hv : ∀ a, V ≤ p.width a)
    (hp : Real.log (modulus pr l) + D₀ ≤ V) :
    let S := shiftSlope187 (restrictTo d p j) pr l (reserves245 d j).card D₀
    rate262 (E:=E) (fun _ => U+B) (modulus pr l) ≤
      S / (Fintype.card C:ℝ) + Module.finrank ℚ E * (U-V+D₀+B+7) := by
  intro S
  have hC : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA : 0 < (p.A : ℝ) := Nat.cast_pos.mpr p.many
  have hμ : V ≤ (∑ a, p.width a) / p.A := by
    rw [le_div_iff₀' hA]
    have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => hv a
    rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hr : ((reserves245 d j).card : ℝ) ≤ (Fintype.card C : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  have hs : (Module.finrank ℚ E : ℝ) * (V-Real.log (modulus pr l)-D₀) ≤
      S / (Fintype.card C:ℝ) := by
    rw [le_div_iff₀' hC]
    change _ ≤ (Fintype.card C : ℝ) * ((Module.finrank ℚ E : ℝ) *
      ((∑ a, p.width a) / p.A - Real.log (modulus pr l))) -
      ((reserves245 d j).card : ℝ) * Module.finrank ℚ E * D₀
    have hf : 0 ≤ (Module.finrank ℚ E : ℝ) := Nat.cast_nonneg _
    linear_combination (Fintype.card C:ℝ) * (Module.finrank ℚ E:ℝ) * hμ +
      (Module.finrank ℚ E:ℝ) * D₀ * hr
  have hpos : 0 ≤ U + B - Real.log (modulus pr l) := by linarith only [hp,hD,hVU,hB]
  rw [rate262,Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, max_eq_right hpos]
  linear_combination hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bound264
