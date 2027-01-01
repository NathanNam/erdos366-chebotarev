import SK1548Basis
import SK1548Pivot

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

omit [IsGalois ℚ E] in
theorem witness1548 (hj : j ∈ pivots (jetSubspace d M 1 g u a)) :
    ∃ n : ℕ, n ≤ Count d ∧ ∃ (f : Fin n → Fin (Count d)) (h : Fin n → Outside1548 d g u a),
      Function.Injective f ∧ Function.Injective h ∧
      (Matrix.of fun i l => earlier1548 d M g u a j (f i) (h l)).det ≠ 0 ∧
      ∃ z : Fin n → E, ∀ c : Outside1548 d g u a,
        (∑ i, z i * (earlier1548 d M g u a j (f i) c : E)) = (M j c.val : E) := by
  let v := fun i c => (earlier1548 d M g u a j i c : E)
  obtain ⟨m,hm,f,h,hf,hh,hd,hs⟩ := smallMinor1548 v
  rw [Fintype.card_fin] at hm
  refine ⟨m,hm,f,h,hf,hh,?_,?_⟩
  · let A := Matrix.of fun i l => earlier1548 d M g u a j (f i) (h l)
    have he : (Matrix.of fun i l => v (f i) (h l)).det = algebraMap (𝓞 E) E A.det :=
      (RingHom.map_det (algebraMap (𝓞 E) E) A).symm
    intro hzero
    exact hd (he.trans (by rw [show A.det = 0 from hzero,map_zero]))
  · have H : (fun c : Outside1548 d g u a => (M j c.val : E)) ∈
        Submodule.span E (Set.range (v ∘ f)) := by
      rw [hs]
      exact before1548 d M g u a j hj
    obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp H
    refine ⟨z,fun c => ?_⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,v] using congrFun hz c

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.witness1548
