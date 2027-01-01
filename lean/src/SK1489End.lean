import SK1488End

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


open scoped BigOperators
open Finset Erdos366.Register
set_option maxHeartbeats 4200000
set_option maxRecDepth 31000
variable {K D : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype D] (g : D → Gal(K/ℚ))

def main1489 (J : D → ℝ × ℝ) (N : ℕ) (Y : ℝ) :=
  interaction1488 g J + width1488 J / 2 * explicit1486 N Y

theorem limit1489 {R : Type} {l : Filter R}
    {J : R → D → ℝ × ℝ} {J₀ : D → ℝ × ℝ}
    (hj : ∀ i, Tendsto (fun x => J x i) l (𝓝 (J₀ i)))
    {y : R → ℝ} (hy : Tendsto y l atTop)
    (n : R → ℕ) (hn : ∀ i, n i ≤ Fintype.card D) :
    Tendsto (fun x => main1489 g (J x) (n x) (y x) -
      (width1488 (J x) * Real.log (y x) + interaction1488 g J₀)) l (𝓝 0) := by
  have ht : Tendsto J l (𝓝 J₀) := tendsto_pi_nhds.mpr hj
  have hw := (width_cont1488.continuousAt.tendsto.comp ht).mul (limit1487 hy n hn)
  have ha := ((continuous1488 g).continuousAt.tendsto.comp ht).sub_const (interaction1488 g J₀)
  have h := ha.add hw
  simp only [Function.comp_def,sub_self,mul_zero,zero_add] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold main1489 residual1487
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.main1489
#print axioms Erdos366.Skeleton.Neutral.limit1489
