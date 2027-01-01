import SK1292End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

theorem fixed1293 (a : ℝ) :
    ∃ β C R₀ : ℝ, 0 ≤ β ∧ -a ≤ β ∧ 0 ≤ C ∧ C ≤ R₀ ∧
    (∀ u, (levels1276 Q u : ℝ) + |β| ≤ R₀) ∧
    ∀ᶠ S : ℝ in atTop, max 1 (2*C) < S ∧
      (∀ u, start1162 (Q.c u) S ≤ C*S) ∧
      (∀ u k i, |levels1162 (Q.c u) S k i -
        clock967 (start1162 (Q.c u) S) S k.castSucc| ≤ β) ∧
      ∀ δ i, mode1178 Q i = true → ∀ k, S^2*(band1178 Q i).lo ≤ initial1263 Q δ S i k := by
  have bt : ∀ᶠ β : ℝ in atTop, ∀ u i, |(A u).h i| ≤ β :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨β,hβ,ha,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and ((eventually_ge_atTop (-a)).and bt)).exists
  have ct : ∀ᶠ C : ℝ in atTop, ∀ u, -((A u).level : ℝ) ≤ C :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C,hC,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and ct).exists
  have rt : ∀ᶠ R : ℝ in atTop, ∀ u, (levels1276 Q u : ℝ) + |β| ≤ R :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨R,hR,hn⟩ := ((eventually_ge_atTop C).and rt).exists
  refine ⟨β,C,R,hβ,ha,hC,hR,hn,?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (2*C)),eventually_ge_atTop (0:ℝ)] with S hs hs₀
  refine ⟨hs,fun u => mul_le_mul_of_nonneg_right (ht ((Q.c u).page ⟨0,(Q.c u).hn⟩)) hs₀,?_,?_⟩
  · intro u k i
    rw [levels1162,add_sub_cancel_left]
    exact hb _ _
  intro δ i hm k
  obtain ⟨g,hg⟩ := left1177 _ hm
  obtain ⟨j,rfl⟩ := g.surjective k
  rw [initial1263,start1261,hg]
  apply le_add_of_nonneg_right
  split
  · exact mul_nonneg hs₀ (band1178 Q i).hi_pos.le
  · exact le_rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed1293
