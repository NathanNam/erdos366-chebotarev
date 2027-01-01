import SK1702Row
import SK1678End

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


open Finset Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open scoped NumberField BigOperators
set_option maxHeartbeats 2500000
variable {v : FinPlace E} {κ a H : ℝ} (Z : ScaledModel v κ) (I : Sector)
    (g : Gal(E/ℚ)) (q r s : ℕ) (D : Band)
    {m : ℕ} {Ω : Type} [Finite Ω] [Nonempty Ω] {J : Env Ω}
    (T : Fin m → Ω → 𝓞 E) (b : Fin m → E)
    (R : Read Z.series (fun _ => J))

omit [IsGalois ℚ E] in
theorem reverseTap1705 {h : Fin m → ℝ} {i : Fin m}
    (hb : Erdos366.Skeleton.Depths.first b i) (hh : Antitone h)
    (hrw : ∀ j, Read.tap (up (a+(H-h j))) (fun _ => T j) ≤ R) :
    Read.tap (up (a+(H-h i))) (fun _ ω => ∑ j, red1664 v.resPrime.property r (b j) *
      modO (v.resPrime.val^r) (T j ω)) ≤ R := by
  refine Read.le_iff.mpr fun V y hy => World.sees_tap.mpr ⟨hy.assigns,?_⟩
  have avail : V.At (up (a+(H-h i))) (fun k ω (j : {j // i ≤ j}) => T j.val (y k ω)) := by
    refine World.at_pi.mpr fun j => ((World.sees_tap.mp (hy.mono (hrw j.val))).2).cool ?_
    intro k
    rw [temp_up,temp_up]
    exact add_le_add_right (sub_le_sub_left (hh j.property) H) a
  refine avail.of_factors (.of_forall fun k ω ω' e => sum_congr rfl fun j _ => ?_)
  by_cases hj : i ≤ j
  · have ej : T j (y k ω) = T j (y k ω') := congrFun e ⟨j,hj⟩
    rw [ej]
  · rw [hb.2 j (lt_of_not_ge hj),redZero1664,zero_mul,zero_mul]

theorem reverse1705 {h : Fin m → ℝ} {i : Fin m}
    (hκ : 0 < κ) (ht : 0 ≤ a+(H-h i)) (hT : ∀ j, J.Typed I (T j))
    (hb : Erdos366.Skeleton.Depths.first b i) (hh : Antitone h)
    (hrw : ∀ j, Read.tap (up (a+(H-h j))) (fun _ => T j) ≤ R) :
    (arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+(H-h i)))).read
      (fun _ ω => ∑ j, red1664 v.resPrime.property r (b j) *
        modO (v.resPrime.val^r) (T j ω)) ≤ R := by
  have tm : J.Typed I (fun ω => ∑ j, red1664 v.resPrime.property r (b j) *
      modO (v.resPrime.val^r) (T j ω)) := by
    intro y y' e
    exact sum_congr rfl fun j _ => by rw [hT j e]
  have upper : arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+(H-h i))) ≤
      Probe.tap (up (a+(H-h i))) := by
    have hle := Erdos366.Tile.upper Z I (incl v) g 0 q r s hκ (D.window_up 0 (a+(H-h i))) ht
      (Eventually.of_forall fun z => by
        by_cases hz : z ∈ D
        · rw [D.up_of_mem _ _ hz,max_eq_right ht]
        · rwa [D.up_of_notMem _ _ hz])
    rwa [zero_add] at hle
  refine Read.le_iff.mpr fun V y hy => (World.sees_read (.of_forall fun _ => tm)).mpr
    ⟨hy.assigns,?_⟩
  have htap := (World.sees_tap.mp (hy.mono (reverseTap1705 Z r T b R hb hh hrw))).2
  exact World.Has.mono (World.has_tap.mpr ⟨hy.assigns.typed (.of_forall fun _ => tm),htap⟩) upper

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reverseTap1705
#print axioms Erdos366.Skeleton.Neutral.reverse1705
