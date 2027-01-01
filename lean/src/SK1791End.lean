import SK1784End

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
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
variable (p : Plan d G) {C : Type} [Fintype C] (ι : C → Alphabet d)
    (a : Fin p.A) (c : C) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    {Ω : World Z.series} (s : ℝ)
omit [IsGalois ℚ E]

theorem projected1791 (y : Ω.Val (fun _ => (restrictTo d p ι).Ω))
    (h : Ω.Sees (((restrictTo d p ι).background.scale s).read Z) y) :
    Ω.Sees (((tapped d p a (ι c)).scale s).read Z) (fun i u => y i u (a,c)) := by
  let f := fun (z : (restrictTo d p ι).Ω) => z (a,c)
  have hf : (restrictTo d p ι).env.Local (p.pkt a (ι c)).env f := fun _ _ _ he => he (a,c)
  change Ω.Sees (((∑ a, ∑ c, project d p ι a c (tapped d p a (ι c))).scale s).read Z) y at h
  rw [map_sum,Test.read_sum] at h
  have block := (World.sees_finset_sup.mp h).2 a (Finset.mem_univ a)
  rw [map_sum,Test.read_sum] at block
  have live := (World.sees_finset_sup.mp block).2 c (Finset.mem_univ c)
  change Ω.Sees (((Test.pull hf (tapped d p a (ι c))).scale s).read Z) y at live
  rw [← Test.pull_scale,Test.read_pull,World.sees_comap (A:=fun _ => (restrictTo d p ι).env)
    (B:=fun _ => (p.pkt a (ι c)).env) (f:=fun _ => f) (.of_forall fun _ => hf)] at live
  exact live.2

theorem extra1791 (c₀ : Alphabet d) (U : Appendix1784 d p) (y : Ω.Val (fun _ => (p.pkt a c₀).Ω))
    (h : Ω.Sees (((tapped d (augment1784 d p U) a c₀).scale s).read Z) y) :
    Ω.Sees (((U.extra a c₀).scale s).read Z) y := by
  erw [tapped1784 d p U a c₀] at h
  change Ω.Sees ((((tapped d p a c₀) + U.extra a c₀).scale s).read Z) y at h
  rw [map_add,Test.read_add] at h
  exact h.mono le_sup_right

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.projected1791
#print axioms Erdos366.Skeleton.Neutral.extra1791
