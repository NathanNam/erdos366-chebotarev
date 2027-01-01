import SK341End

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


open scoped Matrix.Norms.L2Operator
variable {T : Type} [TopologicalSpace T]
set_option maxHeartbeats 13000000

theorem radius450 {P : ℕ → ℂ → Prop}
    (h : ∀ᶠ j in (atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ), P j.1 j.2) :
    ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ n ≥ n₀, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) → P n D := by
  obtain ⟨s,hs,t,ht,hsub⟩ := mem_prod_iff.mp h
  obtain ⟨n₀,hn⟩ := mem_atTop_sets.mp hs
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨n₀,?_⟩
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr)] with M hM
  intro n hN D hD
  apply hsub (a:=(n,D))
  refine ⟨hn n hN,hb ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact hD.trans_lt hM

def good450 (m n : ℕ) (D ω : ℂ) (ε δ : ℝ) (u v : ℂ) (ds : List Row296) : Prop :=
  avg338 m n D ω (tail296 u v) ds / 2 <
    (1+ε) * ((‖u‖^2+‖v‖^2)/2 + (ds.map matrix296).sum) + δ ∧
  ∀ i k p, ‖block341 D (run337 (m:=m) n D ω (tail296 u v) (ds.map (link296 i k)) p)‖ < 1

theorem uniform450 {r ε δ : ℝ} (N : ℕ) (hr₀ : 0 ≤ r) (hr : r < 1)
    (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (S : Set T), IsCompact S →
      ∀ (u v : T → ℂ), Continuous u → Continuous v →
      ∀ ds : List (T → Row296), ds.length ≤ N → (∀ d ∈ ds, row340 d) →
      (∀ t ∈ S, ∀ d ∈ ds, ‖(d t).c‖ ≤ r) →
      ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ n ≥ n₀, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) →
        ∀ ω : ℂ, IsPrimitiveRoot ω (2*(m+1)) → ∀ t ∈ S,
          good450 m n D ω ε δ (u t) (v t) (ds.map (fun f => f t)) := by
  filter_upwards [paired340 (T:=T) N hr₀ hr he] with m hm
  intro S hS u v hu hv ds hl hs hb
  apply radius450
  let W := primitiveRoots (2*(m+1)) ℂ
  have hω : 0 < 2*(m+1) := by omega
  have hall : ∀ᶠ j in (atTop : Filter ℕ) ×ˢ 𝓝 (0:ℂ), ∀ w : ↥W, ∀ t ∈ S,
      good450 m j.1 j.2 w.val ε δ (u t) (v t) (ds.map (fun f => f t)) := by
    refine eventually_all.mpr fun w => ?_
    have hw := (mem_primitiveRoots hω).mp w.property
    filter_upwards [hm w hw S hS u v hu hv ds hl hs hb δ hd, interior341 hw hS hu hv ds hs]
      with j ha hi
    exact fun t ht => ⟨ha t ht,hi t ht⟩
  filter_upwards [hall] with j hj
  exact fun ω h => hj ⟨ω,(mem_primitiveRoots hω).mpr h⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radius450
#print axioms Erdos366.Skeleton.Neutral.good450
#print axioms Erdos366.Skeleton.Neutral.uniform450
