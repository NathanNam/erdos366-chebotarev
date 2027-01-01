import SK1164End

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


open Finset WindowPrice Profile
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
variable {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) (T : Test1162 E)

/-- Spectral 5178–82. The frequency numerator on a signed top is
unchanged. The floor in this copy is a divided by the dilation. -/
def scaled1165 (g : Factor) (j : ℤ) : Test1162 E :=
  { T with
    body := T.body.map (fun p => (g.val⁻¹ • p.1,p.2))
    sep := by
      intro x y h
      exact T.sep x y (fun p hp => h (g.val⁻¹ • p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩))
    taps := T.taps.map (fun t => {t with h := t.h / g.val})
    band := fun i => (T.band i).scale g.val g.property
    h := fun i => T.h i / g.val
    level := j }

omit [IsGalois ℚ E] in
theorem allowed1165 (D : Set ℝ) (ha : allowed1162 D T) (g : Factor) (j : ℤ) :
    allowed1162 D (scaled1165 T g j) := by
  refine ⟨ha.1,?_,ha.2.2⟩
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  exact ha.2.1 t ht

omit [IsGalois ℚ E] in
theorem ordinary1165 (g : Factor) (j : ℤ) (a : ℝ) (δ : Fin T.m → ℝ) :
    reported1162 M T [] a δ g =
      g.val * value1162 M (scaled1165 T g j) (a / g.val) δ := by
  have e (x : Plane) : g.val⁻¹ • x - up (a / g.val) = g.val⁻¹ • (x - up a) := by
    rw [div_eq_inv_mul,up_mul,smul_sub]
  simp only [reported1162,value1162,scaled1165, List.map_map, Function.comp_def,
    List.map_nil,List.toFinset_nil,sup_empty,sup_bot_eq,e,sub_div]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scaled1165
#print axioms Erdos366.Skeleton.Neutral.allowed1165
#print axioms Erdos366.Skeleton.Neutral.ordinary1165
