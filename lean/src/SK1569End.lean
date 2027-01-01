import SK1568End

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


open Finset Real Global366.GainLink.Packet
set_option maxRecDepth 15000
variable {K H : Type} [Fintype K] [Fintype H] (M : K → Rows d) (j : K → Fin (Count d))
  (c : K → ℝ) (hc : ∀ k, 0 < c k) (τ : H → Gal(E/ℚ)) (U : H → Band)

def tests1569 (g : Gal(E/ℚ)) :=
  (cells1568 d M j g).disjSum (univ.filter fun l => τ l = g)

def panel1569  : (K × Fin d.mesh.N) ⊕ H → Band :=
  Sum.elim (band1568 d c hc) U

def height1569 (g : Gal(E/ℚ)) : (K × Fin d.mesh.N) ⊕ H → ℕ :=
  Sum.elim (depth1568 d M j g) (fun _ => 1)

omit [IsGalois ℚ E] in
theorem sizes1569 (g : Gal(E/ℚ)) :
    ∀ i ∈ tests1569 d M j τ g, height1569 (H:=H) d M j g i ∈ Set.Icc 1 (max 1 (Fintype.card L)) := by
  rintro (i|l) hi
  · have h := (tall1568 d M j g (inl_mem_disjSum.mp hi)).1
    exact ⟨h.1,h.2.trans (le_max_right _ _)⟩
  · exact ⟨le_rfl,le_max_left _ _⟩

omit [IsGalois ℚ E] in
theorem bill1569 :
    (∑ g : Gal(E/ℚ), ∑ i ∈ tests1569 d M j τ g,
      (height1569 (H:=H) d M j g i:ℝ) * (panel1569 d c hc U i).len) =
      (∑ k, deduction d (M k) (j k)) + ∑ l, (U l).len := by
  unfold tests1569
  simp_rw [sum_disjSum]
  rw [sum_add_distrib]
  refine congrArg₂ (· + ·) (sum1568 d M j c hc) ?_
  change (∑ g : Gal(E/ℚ), ∑ l ∈ univ.filter (fun l => τ l = g), ((1:ℕ):ℝ) * (U l).len) = _
  simp only [Nat.cast_one,one_mul,sum_filter]
  rw [sum_comm]
  simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tests1569
#print axioms Erdos366.Skeleton.Neutral.panel1569
#print axioms Erdos366.Skeleton.Neutral.height1569
#print axioms Erdos366.Skeleton.Neutral.sizes1569
#print axioms Erdos366.Skeleton.Neutral.bill1569
