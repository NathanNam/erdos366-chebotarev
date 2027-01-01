import SK1547End
import SK1552End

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


open Erdos366.QuotientTerm
open Real Asymptotics Erdos366.ShadowGate Erdos366.ShadowHeight

theorem poly1558 (A B : ℝ) :
    ∀ᶠ G : ℕ in atTop, A + B * (log G)^5 ≤ (G:ℝ)^(1/8:ℝ) := by
  have hl (k : ℕ) : (fun G : ℕ => (log G)^k) =o[atTop] (fun G => (G:ℝ)^(1/8:ℝ)) := by
    have small := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show 0 < (1/8:ℝ) by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_natCast] using small
  have result := ((hl 0).const_mul_left A).add ((hl 5).const_mul_left B)
  filter_upwards [result.def zero_lt_one] with G bound
  have hp : 0 ≤ (G:ℝ)^(1/8:ℝ) := by positivity
  simp only [pow_zero,mul_one,one_mul,Real.norm_eq_abs,abs_of_nonneg hp] at bound
  exact (le_abs_self _).trans bound

omit [Fintype L] in
theorem aligned1558 {R : ℝ} {t u : Tree L Unit} (h : Erdos366.ShadowAngles.Matches R t u)
    (w : L → ℝ) : nodes u = nodes t ∧ Erdos366.ShadowHeight.total w u = Erdos366.ShadowHeight.total w t := by
  induction t generalizing u with
  | leaf J n =>
    cases u with
    | leaf B m =>
      change n = m at h
      subst m
      exact ⟨rfl,rfl⟩
    | node => exact False.elim h
  | node J m l r il ir =>
    cases u with
    | leaf => exact False.elim h
    | node K k a b =>
      obtain ⟨na,wa⟩ := il h.2.2.1
      obtain ⟨nb,wb⟩ := ir h.2.2.2
      constructor
      · rw [nodes,nodes,na,nb]
      · rw [Erdos366.ShadowHeight.total,Erdos366.ShadowHeight.total,wa,wb]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.poly1558
#print axioms Erdos366.Skeleton.Neutral.aligned1558
