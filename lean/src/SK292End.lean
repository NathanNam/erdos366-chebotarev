import SK292Score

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


open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 7800000

/-- A strict disk input yields a strict disk output. The increment is
split into its isolated value and a holomorphic fraction. -/
theorem pairStep292 (x c u v h k : ℂ) (hx : ‖x‖ < 1) (hc : ‖c‖ < 1) :
    let t := (Real.sqrt (1 - ‖c‖^2) : ℂ)
    let y := (x+star c)/(1+c*x)
    let a := t*(u+h+x*star k)/(1+c*x)
    let b := t*(v+k+x*star h)/(1+c*x)
    ‖y‖ < 1 ∧ Q (swap292 y) ![a,b] =
      Q (swap292 x) ![u,v] + (increment (swap292 c) 0 0 ![h,k]).re +
        2 * (extra292 c x u v h k).re := by
  intro t y a b
  have hp : 0 < 1 - ‖c‖^2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hc)
  have ht : star t = t := by simp [t]
  have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hs : star t * t = 1 - star c * c := by
    rw [ht,← pow_two]
    unfold t
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp.le,Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
  have h₁ : ‖swap292 c‖ < 1 := (pairNorm241 c).trans_lt hc
  have h₂ : ‖swap292 x‖ < 1 := (pairNorm241 x).trans_lt hx
  obtain ⟨_,_,hy,hq⟩ := at_node (sym292 c) (sym292 x) h₁ h₂
    (residual292 t c hs) ![u,v] ![h,k]
  have hd := ne292 hc hx
  rw [squeeze292 t c x ht ht0 hd] at hy hq
  rw [shift292,move292 _ _ _ _ _ hd,score292 _ _ _ _ _ _ hd,Complex.add_re,
    two_mul,Complex.add_re,← two_mul,← add_assoc] at hq
  exact ⟨(pairNorm241 y).symm.trans_lt hy,hq⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairStep292
