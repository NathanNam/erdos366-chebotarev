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


open WindowPrice
open scoped BigOperators
variable {C : Type} [Fintype C] [Nonempty C]
  (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
  (v : FinPlace E) (D₀ : ℝ)
local notation "R₀" => restrictTo d p j
local notation "S₀" => shiftSlope187 R₀ pr l (Finset.card (reserves245 d j)) D₀
local notation "M₀" => (1 : Matrix C C (𝓞 E))
local notation "b₀" => debit228 d p j sys pr l
local notation "ι₀" => cells229 R₀ C
local notation "ord₀" => (ι₀ ≃ Fin (Fintype.card ι₀))
local notation "F₀" => shiftCost187 R₀ sys pr l
set_option maxHeartbeats 9500000

omit [IsGalois ℚ E]
local notation "k₀" => (Fintype.card C : ℝ)
local notation "N₀" => (Module.finrank ℚ E : ℝ)


omit [Nonempty C] in
theorem ceiling264 {U : ℝ} (hD : 0 ≤ D₀) (hu : ∀ a, p.width a ≤ U) :
    S₀ ≤ k₀ * N₀ * U := by
  have hlog : 0 ≤ Real.log (modulus pr l) := Real.log_nonneg
    (by exact_mod_cast Nat.succ_le_of_lt (modulusPositive pr l))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun a _ => hu a
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at hsum
  have ha : 0 < (p.A:ℝ) := Nat.cast_pos.mpr p.many
  have hfee : fee R₀ pr l ≤ N₀ * U := by
    change N₀ * ((∑ a, p.width a) / p.A - Real.log (modulus pr l)) ≤ _
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ hlog).trans ((div_le_iff₀ ha).mpr hsum)) (Nat.cast_nonneg _)
  rw [shiftSlope187, mul_assoc k₀ N₀ U]
  refine (sub_le_self _ ?_).trans (mul_le_mul_of_nonneg_left hfee (Nat.cast_nonneg _))
  positivity

theorem uniform264 (s : ℝ) :
    (𝔼 i, price245 R₀ (fun _ => s/k₀) i) = s ∧
    ∀ i, price245 R₀ (fun _ => s/k₀) i = s := by
  have : Nonempty (Fin (restrictTo d p j).A) := ⟨⟨0,p.many⟩⟩
  have hk : 0 < k₀ := Nat.cast_pos.mpr Fintype.card_pos
  have h (i : Fin (restrictTo d p j).A × C) :
      price245 R₀ (fun _ => s/k₀) i = s := by unfold price245; field_simp
  exact ⟨by simp only [h,Fintype.expect_const],h⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ceiling264
#print axioms Erdos366.Skeleton.Neutral.uniform264
