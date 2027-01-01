import SK244Excess
import SK241End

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


open Finset
open scoped BigOperators

/-- An individual signal need not obey the global second moment cap. -/
theorem local244 {ν I J : Type} [Fintype I] [Fintype J] [Fintype (ν → Bool)]
    (u : I → ν) (v : J → ν) (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (z : I → ℂ) (w : J → ℂ) (i : I) (j : J)
    (a : ℂ) (l r : ℂ) {q t m n y : ℝ}
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hz : z i = l * a / y) (hw : w j = r * star a / y)
    :
    let h := q+t
    let δ := (m+n)/(2*y)
    let H := h + δ
    let R := H + m + n
    let A := R/(H+m)
    let B := R/(H+n)
    let d := H*R/((H+m)*(H+n))
    let c := l*r/(R:ℂ)
    ‖l‖^2 = m*A → ‖r‖^2 = n*B →
    ((∑ k, ‖z k‖^2) + (∑ k, ‖w k‖^2)) ≤
      (m*A+n*B)*((‖a‖^2+1)/y^2) + h*d →
    ‖c‖ < 1 ∧
    (𝔼 t' : ν → Bool, signedQ241 u v i j z w c t')/2 -
        (h+m+n)/2 + rawBetween (q,q+m) (-(t+n),-t)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) + (m+n)/2 * ((‖a‖^2+1)/y^2 - 1) := by
  intro h δ H R A B d c hl hr he
  have hh : 0 < h := add_pos hq ht
  have hp := zero_lt_one.trans_le hy
  have hδ : 0 < δ := div_pos (add_pos hm hn) (by positivity)
  have hH : 0 < H := add_pos hh hδ
  have hR : 0 < R := add_pos (add_pos hH hm) hn
  let b := m*n/((H+m)*(H+n))
  have hb : ‖c‖^2 = b := crossSize241 hm hn hH l r hl hr
  obtain ⟨hd',_,eq,_⟩ := balance241 hm hn hh hδ
  have h1 : 0 < 1-b := lt_of_lt_of_eq hd' eq.symm
  have hc : ‖c‖ < 1 := (sq_lt_one_iff₀ (norm_nonneg c)).mp (hb.trans_lt (sub_pos.mp h1))
  refine ⟨hc,?_⟩
  rw [reflect241]
  apply bill244 hm hn hh hy
  refine (sample241 u v hu hv hd z w i j c hc).trans_le ?_
  rw [hz,hw]
  have hh' := crossPhase241 (y := y) hR l r a
  change (star c * _ * _).re = R * ‖c‖^2 * _ at hh'
  rw [hh',hb]
  exact div_le_div_of_nonneg_right (sub_le_sub he le_rfl) h1.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.local244
