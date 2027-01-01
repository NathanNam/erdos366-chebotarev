import SK1531End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Finset
set_option maxHeartbeats 4800000
variable (M : Rows d) (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ)
  (j : Fin (Count d))

abbrev Outside1548 := {c : Alphabet d // ¬active185 d g u a c}

def earlier1548 (i : Fin (Count d)) (c : Outside1548 d g u a) : 𝓞 E :=
  if i < j then M i c.val else 0

omit [IsGalois ℚ E] in
theorem before1548 (hj : j ∈ pivots (jetSubspace d M 1 g u a)) :
    (fun c : Outside1548 d g u a => (M j c.val : E)) ∈
      Submodule.span E (Set.range fun i c => (earlier1548 d M g u a j i c : E)) := by
  rw [jets185,Matrix.one_mul,pivots,mem_filter] at hj
  obtain ⟨_,v,hv,hj,late⟩ := hj
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨fun i => -(v j)⁻¹ * v i,?_⟩
  funext c
  have off : (∑ i, v i * (M i c.val : E)) = 0 :=
    off185 M _ hv c.val (fun h => c.property h.1)
  have eq : (∑ i, v i * (earlier1548 d M g u a j i c : E)) + v j * (M j c.val : E) = 0 := by
    refine Eq.trans ?_ off
    have key : (∑ i : Fin (Count d), if i = j then v j * (M j c.val : E) else 0) =
        v j * (M j c.val : E) := by simp
    rw [← key,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [earlier1548,h,h.ne]
    · subst i; simp [earlier1548]
    · simp [earlier1548,not_lt_of_ge h.le,h.ne',late i h]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  rw [eq_neg_of_add_eq_zero_left eq]
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Outside1548
#print axioms Erdos366.Skeleton.Neutral.earlier1548
#print axioms Erdos366.Skeleton.Neutral.before1548
