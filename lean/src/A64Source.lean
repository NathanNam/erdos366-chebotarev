import A64Witness

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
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


open Erdos366.Jets
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z}
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

variable [IsGalois ℚ E]

/-- The transfer with the labels (automorphism, integer) of the source.
Use a single fixed embedding for the two labels. -/
theorem slots (Z : ScaledModel v κ) (hκ : 0 < κ) (ι : E →+* ℂ_[v.resPrime])
    (a : ℝ) (I : Sector) (hs : IsBand b) (hi : SimpleBand p b) (hb : 0 < logHaar b)
    {σ τ : E ≃ₐ[ℚ] E} (hne : (σ,s) ≠ (τ,t))
    (hu : u ≠ 0) (hd : d ≠ 0) (hx : 0 < nu v.resPrime u) (hy : 0 < nu v.resPrime d)
    (_hj : 1 ≤ j) (hk : 1 ≤ k) (_hn : 1 ≤ n)
    (hm : l+1 < m) (hl : max j k+n-1 ≤ l+1)
    (hE : max ((p:ℝ)^s * nu v.resPrime u) ((p:ℝ)^t * nu v.resPrime d) ≤
      (n:ℝ)*Real.log p)
    (hX : max (nu v.resPrime u) (nu v.resPrime d) ≤ (p:ℝ)^(m-(l+1))*Real.log p) :
    let B : Frame Z (l+1) m b := ⟨hκ,hm,hs⟩
    let g := branchOf (v := v) ι σ
    let h := branchOf (v := v) ι τ
    let U := frameJet B (up a) I s g j (x := nu v.resPrime u) ⟨hx.le,(le_max_left ..).trans hX⟩
    let V := frameJet B (up a) I t h k (x := nu v.resPrime d) ⟨hy.le,(le_max_right ..).trans hX⟩
    let A := Supplies U V
    let C := Supplies (U.pull (up a) (overLit Z E (l+1))) (V.pull (up a) (overLit Z E (l+1)))
    let D := nu v.resPrime d ≤ min (nu v.resPrime u) (((j-k+1:ℕ):ℝ)*contact s g t h)
    (C ↔ A) ∧
    (A ↔ nu v.resPrime d ≤ nu v.resPrime u ∧
      (slotXi (prism v.resPrime) s g)^j ∈ slotJet t h d k) ∧
    (k ≤ j → (D → A) ∧ (¬ p ∣ j.choose (k-1) → (A ↔ D))) :=
  lemma_6_11 (Z := Z) ⟨hκ,hm,hs⟩ (up a) I hi hb (distinct (v := v) ι hne) hu hd hk hX hE hl

end
end Erdos366.Action
