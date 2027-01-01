import SK241Mean
import SK241Bill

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

/-- Conjugate markers on the positive reciprocal bands (q,q+m) and
(v,v+n). Reflection of the second band places the gap at q+v. -/
theorem reflect241 (q v m n : ℝ) :
    rawBetween (q,q+m) (-(v+n),-v) = rawBetween (q+v,q+v+m) (-n,0) := by
  unfold rawBetween
  dsimp only
  rw [show -v-q = 0-(q+v) by ring,show -v-(q+m) = 0-(q+v+m) by ring,
    show -(v+n)-q = -n-(q+v) by ring,show -(v+n)-(q+m) = -n-(q+v+m) by ring]

/-- Strict allowance for one signed two-sensor block. The diagonal
budget is over the whole sample. No per-sample cap is used. -/
theorem pairBudget241 {ν I J X : Type} [Fintype I] [Fintype J] [Fintype (ν → Bool)]
    [Fintype X]
    (u : I → ν) (v : J → ν) (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (z : X → I → ℂ) (w : X → J → ℂ) (i : I) (j : J)
    (a : X → ℂ) (l r : ℂ) {q t m n y : ℝ}
    (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hz : ∀ x, z x i = l * a x / y) (hw : ∀ x, w x j = r * star (a x) / y)
    (hs : (𝔼 x, ‖a x‖^2) + 1 ≤ y^2) :
    let h := q+t
    let δ := (m+n)/(2*y)
    let H := h + δ
    let R := H + m + n
    let A := R/(H+m)
    let B := R/(H+n)
    let d := H*R/((H+m)*(H+n))
    let c := l*r/(R:ℂ)
    ‖l‖^2 = m*A → ‖r‖^2 = n*B →
    (𝔼 x, ((∑ k, ‖z x k‖^2) + (∑ k, ‖w x k‖^2))) ≤
      (m*A+n*B)*(((𝔼 x, ‖a x‖^2)+1)/y^2) + h*d →
    ‖c‖ < 1 ∧
    (𝔼 t' : ν → Bool, 𝔼 x, signedQ241 u v i j (z x) (w x) c t')/2 -
        (h+m+n)/2 + rawBetween (q,q+m) (-(t+n),-t)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) := by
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
  apply bill241 hm hn hh hy hs
  have hg := meanQ241 u v hu hv hd z w i j a l r hR hz hw hc
  refine hg.trans_le ?_
  change ‖l*r/(R:ℂ)‖^2 = b at hb
  rw [hb]
  exact div_le_div_of_nonneg_right (sub_le_sub he le_rfl) h1.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reflect241
#print axioms Erdos366.Skeleton.Neutral.pairBudget241
