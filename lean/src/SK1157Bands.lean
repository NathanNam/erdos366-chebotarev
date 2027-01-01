import SK175Law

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


open Real Finset WindowPrice
set_option maxHeartbeats 5100000
set_option maxRecDepth 47000

def widen1157 (G : ℕ) := exp (exp (-(log G)^2))

theorem wider1157 (G : ℕ) : 1 < widen1157 G :=
  Real.one_lt_exp_iff.mpr (exp_pos _)

def narrow1157 (G : ℕ) (l : L) (s : ℝ) (hs : 0 < s) : Band :=
  let b := 1/(s * share d l * widen1157 G)
  have hx := (zero_lt_one.trans (wider1157 G))
  have hy : 0 < share d l := by unfold share; positivity
  have hb : 0 < b := by unfold b; positivity
  ⟨b/2,b,half_pos hb,half_lt_self hb⟩

omit [IsGalois ℚ E] in
theorem nominal1157 (G : ℕ) (l : L) (s : ℝ) (hs : 0 < s)
    (t : ℝ) (ht : 2 < t) (hst : 0 < s*t) :
    (narrow1157 d G l (s*t) hst).hi < (narrow1157 d G l s hs).lo := by
  have hx := zero_lt_one.trans (wider1157 G)
  have hy : 0 < share d l := by unfold share; positivity
  change 1/(s*t*share d l*widen1157 G) < 1/(s*share d l*widen1157 G)/2
  rw [div_div]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  convert mul_lt_mul_of_pos_left ht (show 0 < s*share d l*widen1157 G by positivity) using 1
  ring

omit [IsGalois ℚ E] in
theorem reciprocal1157 (p : Plan d G) (l : L) (g : Gal(E/ℚ)) (s : ℝ) (hs : 0 < s) :
    reciprocal d p (l,g,narrow1157 d G l s hs) =
      (s,s*(2*(widen1157 G)^2)) := by
  have hx := zero_lt_one.trans (wider1157 G)
  have hy : 0 < share d l := by unfold share; positivity
  have hk := p.pos
  simp only [reciprocal,expanded,narrow1157,Real.exp_neg (exp (-(log G)^2)),
    ← show widen1157 G = exp (exp (-(log G)^2)) from rfl]
  apply Prod.ext <;> dsimp only <;> field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.widen1157
#print axioms Erdos366.Skeleton.Neutral.wider1157
#print axioms Erdos366.Skeleton.Neutral.narrow1157
#print axioms Erdos366.Skeleton.Neutral.nominal1157
#print axioms Erdos366.Skeleton.Neutral.reciprocal1157
