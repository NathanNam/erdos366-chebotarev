import Y19Lift

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s t : Set ℝ} {l d : ℕ}
    (B : Frame Z (l+1) d s) (C : Frame Z (l+1) d t) (I : Sector)
    (E : Type) [Field E] [NumberField E] (m : ℕ)

/-- All the pieces fit under masters with the same energy, the frame ceiling. -/
theorem ceiling_admissible (p : Nat.Primes) (n k : ℕ) :
    ceiling p n k ∈ Icc 0 (ceiling p n k) := by
  have h : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  exact ⟨mul_nonneg (pow_nonneg (zero_le_one.trans h) _) (Real.log_nonneg h),le_rfl⟩

def roof :=
  (copies (Fin m) (multi Z E (block B I (ceiling_admissible v.resPrime (l+1) d)))).pull
    (literalVec Z E (l+1) m)

theorem roof_union : roof B I E m ⊔ roof C I E m = roof (union_frame B C) I E m := by
  unfold roof
  rw [← BProbe.pull_sup,← copies_join,← multi_join,block_union]

theorem roof_size (hi : Inside v.resPrime.val s) :
    (roof B I E m).cap =
      (m : ℝ) * (Fintype.card (Over.Ix E) •
        ((l+1 : ℕ) * (ceiling v.resPrime (l+1) d * width s))) := by
  unfold roof
  rw [literal_top B I E _ hi,copies_cap,multi_size,block_cap,Fintype.card_fin]

theorem roof_disjoint (hi : Inside v.resPrime.val (s ∪ t)) (hd : Disjoint s t) :
    roof B I E m ⊓ roof C I E m = ⊥ := by
  have hs : Inside v.resPrime.val s := by
    obtain ⟨u,hu,h⟩ := hi
    exact ⟨u,subset_union_left.trans hu,h⟩
  have ht : Inside v.resPrime.val t := by
    obtain ⟨u,hu,h⟩ := hi
    exact ⟨u,subset_union_right.trans hu,h⟩
  apply BProbe.cap_eq_zero.mp
  have H := BProbe.cap_modular (roof B I E m) (roof C I E m)
  rw [roof_union,roof_size _ _ _ _ hi,roof_size _ _ _ _ hs,roof_size _ _ _ _ ht,
    width_union B.band C.band hd,mul_add,mul_add,smul_add,mul_add] at H
  exact add_left_cancel (H.trans (add_zero _).symm)

end
end Erdos366.Bands
