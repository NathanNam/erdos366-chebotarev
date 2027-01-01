import SK1549Clear
import SK1548End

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
theorem integral1549 (hj : j ∈ pivots (jetSubspace d M 1 g u a)) :
    ∃ n : ℕ, n ≤ Count d ∧ ∃ (f : Fin n → Fin (Count d)) (h : Fin n → Outside1548 d g u a),
      let B := Matrix.of fun i l => earlier1548 d M g u a j (f i) (h l)
      Function.Injective f ∧ Function.Injective h ∧ B.det ≠ 0 ∧
      (∀ i, f i < j) ∧ ∃ w : Fin n → 𝓞 E, ∀ c : Alphabet d, ¬active185 d g u a c →
        B.det * M j c = ∑ i, w i * M (f i) c := by
  obtain ⟨k,hk,f,h,hf,hh,hd,z,hz⟩ := witness1548 d M g u a j hj
  refine ⟨k,hk,f,h,?_⟩
  intro B
  have early (i : Fin k) : f i < j := by
    by_contra he
    apply hd
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro l
    exact ite_eq_right he
  refine ⟨hf,hh,hd,early,?_⟩
  obtain ⟨w,hw⟩ := clearRows1549 (fun i => earlier1548 d M g u a j (f i))
    (fun c : Outside1548 d g u a => M j c.val) h z hz
  refine ⟨w,fun c hc => ?_⟩
  refine (hw ⟨c,hc⟩).symm.trans (sum_congr rfl fun i _ => ?_)
  change w i * (if f i < j then M (f i) c else 0) = _
  rw [ite_eq_left (early i)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integral1549
