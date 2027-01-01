import N64Cost

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}


theorem checked_model (I : Sector)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m)) (hu : u ≠ 0) :
    Model (chooseRep (ordinary Z (l+1) m)) (block B I hx) u (l+1) (width b) := by
  refine ⟨hu,stable_one Z I (fit B hx),?_,block_cap B I hx,single B I hx⟩
  rw [cutIdeal,Ideal.span_le]
  intro c hc
  change c ∈ ann (chooseRep (ordinary Z (l+1) m)) (block B I hx)
  rcases hc with rfl|hc
  · rw [mem_ann]
    apply Coeff.star_zero_of
    apply (GermRing.eq_zero (u := Z.U.toFilter) (X := T Z (l+1))
      (x := (chooseRep (ordinary Z (l+1) m)).rep ((p:(prism v.resPrime).A)^(l+1)))).mp
    rw [represents,map_pow,map_natCast,← Nat.cast_pow]
    exact GermRing.cast_zero (t_cast Z (l+1))
  · obtain rfl := Set.mem_singleton_iff.mp hc
    rw [mem_ann,star_of_eq _ _ (on_bracket Z _ _ u)]
    exact block_killed B I hx hu

end
end Erdos366.Drop
