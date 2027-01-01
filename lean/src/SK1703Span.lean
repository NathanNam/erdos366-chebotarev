import SK1653List
import SK1677End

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


open Erdos366.BatchGate Erdos366.RingGate Finset
open OAI.NumberTheory.Beal.Profile
open scoped NumberField
set_option maxHeartbeats 730000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable {K : Type} [Field K] [NumberField K] {v₀ : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v₀ κ) {Ω : Type} [Finite Ω] [Nonempty Ω] {D : Env Ω}
    {N : ℕ} (v : FinPlace E)

theorem spanTap1703 (A : Set (Fin N → rf186 v)) (x : Fin N → Ω → 𝓞 E)
    (t : ℝ) (V : Read Z.series (fun _ => D))
    (r : Fin N → rf186 v) (hr : r ∈ Submodule.span (rf186 v) A)
    (hA : ∀ z ∈ A, Read.tap (up t) (fun _ y => ∑ j, z j * residueMap v (x j y)) ≤ V) :
    Read.tap (up t) (fun _ y => ∑ j, r j * residueMap v (x j y)) ≤ V := by
  refine Read.le_iff.mpr fun W y hy => World.sees_tap.mpr ⟨hy.assigns,?_⟩
  induction hr using Submodule.span_induction with
  | mem z hz => exact (World.sees_tap.mp (hy.mono (hA z hz))).2
  | zero =>
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    exact W.at_const _ (fun _ => (0 : rf186 v))
  | add z z' _ _ hz hz' =>
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    exact hz.map₂ hz' (fun _ r s => r+s)
  | smul c z _ hz =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact hz.map (fun _ r => c*r)

theorem pointTap1703 (x : Fin N → Ω → 𝓞 E) (i : Fin N) (base t u : ℝ)
    (V : Read Z.series (fun _ => D)) (ht : t ≤ u)
    (hx : Read.tap (up (base+u)) (fun _ => x i) ≤ V) :
    Read.tap (up (base+t)) (fun _ y => ∑ j, Erdos366.Skeleton.Depths.row (rf186 v) i j *
      residueMap v (x j y)) ≤ V := by
  refine Read.le_iff.mpr fun W y hy => World.sees_tap.mpr ⟨hy.assigns,?_⟩
  simp only [Erdos366.Skeleton.Depths.row,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  refine ((World.sees_tap.mp (hy.mono hx)).2.map (fun _ => residueMap v)).cool ?_
  intro s
  rw [temp_up,temp_up]
  exact add_le_add_right ht _

theorem blankTap1703 {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix (Fin N) A (𝓞 E)) (R : Matrix (Fin N) (Fin N) (𝓞 E))
    (U : Matrix (Fin N) B (𝓞 E)) (X : A → Ω → 𝓞 E) (Y : B → Ω → 𝓞 E)
    (r : Fin N → rf186 v) (hr : r ∈ residueSubspace v R)
    (base t H : ℝ) (V : Read Z.series (fun _ => D)) (ht : t ≤ H)
    (hy : ∀ z, Read.tap (up (base+H)) (fun _ => Y z) ≤ V) :
    Read.tap (up (base+t)) (fun _ y => ∑ i, r i * residueMap v
      ((∑ a, (R*M) i a * X a y) + ∑ b, U i b * Y b y)) ≤ V := by
  have cancel (y : Ω) :
      (∑ i, r i * residueMap v (∑ a, (R*M) i a * X a y)) = 0 := by
    simp only [map_sum,map_mul,Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    simp only [←mul_assoc,←Finset.sum_mul,blankOnly1653 v R M hr,zero_mul]
  refine Read.le_iff.mpr fun W y hy₀ => World.sees_tap.mpr ⟨hy₀.assigns,?_⟩
  have seen : W.At (up (base+t)) (fun q ω z => Y z (y q ω)) := by
    refine World.at_pi.mpr fun z => ?_
    refine (World.sees_tap.mp (hy₀.mono (hy z))).2.cool ?_
    intro s
    rw [temp_up,temp_up]
    exact add_le_add_right ht _
  simp only [map_add,mul_add,Finset.sum_add_distrib,cancel,zero_add]
  exact seen.map (fun _ f => ∑ i, r i * residueMap v (∑ z, U i z * f z))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spanTap1703
#print axioms Erdos366.Skeleton.Neutral.pointTap1703
#print axioms Erdos366.Skeleton.Neutral.blankTap1703
