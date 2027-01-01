import SK691End
import SK395End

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


open PowerPrice Sensor WindowPrice Erdos366.Chain
variable {K I D X J : Type} [Field K] {A : Env X} [Fintype D] [DecidableEq D]
    {bs : List (Link I D)} {e : D → I}
    (P : Mux K A J D bs.length) (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (ρ : I → ℝ) (κ : ℝ)
set_option maxHeartbeats 5500000
set_option maxRecDepth 19000

def gridCost696 (H : ℝ) : I → ℝ := fun j =>
  assemble662 hb (fun i => loss395 P H i 0) (fun j i => loss395 P H i j.succ) j + κ * ρ j

theorem head696 (H : ℝ) (i : D) :
    gridCost696 P hb ρ κ H (e i) = H^2 * (P.base i).lo +
      (P.base i).lo / (1 - ratio (P.base i)) * H + κ * ρ (e i) := by
  have hu := label662 hb (fun i => loss395 P H i 0)
    (fun j i => loss395 P H i j.succ) (.inl i)
  change assemble662 hb _ _ (e i) = loss395 P H i 0 at hu
  rw [gridCost696,hu]
  simp [loss395,Mux.score,Mux.floorScore,Mux.height,Mux.coeffScore,bandAt_lo]

theorem edge696 (H : ℝ) (j : Fin bs.length) (i : D) :
    gridCost696 P hb ρ κ H ((bs.get j).e i) =
      (bandAt (P.base i) j.succ.val).lo * H + κ * ρ ((bs.get j).e i) := by
  have hu := label662 hb (fun i => loss395 P H i 0)
    (fun j i => loss395 P H i j.succ) (.inr (j,i))
  change assemble662 hb _ _ ((bs.get j).e i) = loss395 P H i j.succ at hu
  rw [gridCost696,hu,diff395]

theorem linear696 {a c g : ℝ} (h : g < a) :
    ∀ᶠ H : ℝ in atTop, g*H < a*H + c := by
  filter_upwards [eventually_gt_atTop (-c / (a-g))] with H hh
  have hu := (div_lt_iff₀ (sub_pos.mpr h)).mp hh
  linarith

theorem square696 {a c x : ℝ} (g : ℝ) (h : 0 < a) :
    ∀ᶠ H : ℝ in atTop, g*H < H^2*a + c*H + x := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop ((g+1-c)/a),
    eventually_gt_atTop (-x)] with H h₁ h₂ h₃
  have hu := mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp h₂) h₁
  linarith

theorem spread696 :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ᶠ H : ℝ in atTop,
      let w := gridCost696 P hb ρ κ H
      (∀ j, g*H ≤ w j) ∧
      (∀ i k, (P.base i).lo < (P.base k).lo → w (e i) + g*H ≤ w (e k)) ∧
      ∀ (j : Fin bs.length) i k,
        (bandAt (P.base i) j.succ.val).lo < (bandAt (P.base k) j.succ.val).lo →
        w ((bs.get j).e i) + g*H ≤ w ((bs.get j).e k) := by
  let l := fun (j : Fin bs.length) i => (bandAt (P.base i) j.succ.val).lo
  have h₁ : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ j i, g < l j i :=
    eventually_all.mpr fun j => eventually_all.mpr fun i =>
      (gt_mem_nhds (bandAt (P.base i) j.succ.val).pos).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ j i k, l j i < l j k → g < l j k - l j i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases h : l j i < l j k
    · exact ((gt_mem_nhds (sub_pos.mpr h)).filter_mono nhdsWithin_le_nhds).mono fun _ hg _ => hg
    · exact Eventually.of_forall fun _ hu => (h hu).elim
  filter_upwards [h₁,h₂] with g hg hgap
  dsimp only
  refine Eventually.and ?_ (Eventually.and ?_ ?_)
  · have h : Finite I := Finite.of_surjective _ hb.surjective
    refine eventually_all.mpr fun j => ?_
    obtain ⟨u,rfl⟩ := hb.surjective j
    rcases u with i | ⟨j,i⟩
    · change ∀ᶠ H : ℝ in atTop, g*H ≤ gridCost696 P hb ρ κ H (e i)
      simp only [head696]
      exact (square696 g (P.base i).pos).mono fun _ ht => ht.le
    · change ∀ᶠ H : ℝ in atTop, g*H ≤ gridCost696 P hb ρ κ H ((bs.get j).e i)
      simp only [edge696]
      exact (linear696 (hg j i)).mono fun _ ht => ht.le
  · refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    simp only [head696]
    by_cases hu : (P.base i).lo < (P.base k).lo
    · filter_upwards [square696 (c:=(P.base k).lo / (1 - ratio (P.base k)) -
        (P.base i).lo / (1 - ratio (P.base i))) (x:=κ*ρ (e k)-κ*ρ (e i))
        g (sub_pos.mpr hu)] with H hH
      exact fun _ => by linarith
    · exact Eventually.of_forall fun _ h => (hu h).elim
  · refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    simp only [edge696]
    by_cases hu : l j i < l j k
    · filter_upwards [linear696 (c:=κ*ρ ((bs.get j).e k)-κ*ρ ((bs.get j).e i))
        (hgap j i k hu)] with H hH
      dsimp only [l] at hH
      exact fun _ => by linarith
    · exact Eventually.of_forall fun _ h => (hu h).elim

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gridCost696
#print axioms Erdos366.Skeleton.Neutral.head696
#print axioms Erdos366.Skeleton.Neutral.edge696
#print axioms Erdos366.Skeleton.Neutral.linear696
#print axioms Erdos366.Skeleton.Neutral.square696
#print axioms Erdos366.Skeleton.Neutral.spread696
