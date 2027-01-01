import SK1471End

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {T : Test1162 K}
    {κ Z : ℝ} {M : ℕ}

structure Signal1472 (T : Test1162 K) where
  n : ℕ
  pos : 0 < n
  g : Fin n → Gal(K/ℚ)
  B : Fin n → Band
  disjoint : ∀ i j, i ≠ j → g i = g j → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo
  col : Fin n → Fin T.m
  inject : Function.Injective col
  bands : ∀ i, T.band (col i) = B i
  sector : Sector
  f : T.X → K
  full : ∀ i, full1162 T (col i) ∧ (T.w (col i)).cut.I = sector
  conjugate : ∀ i x, arg1162 T (col i) x = g i (f x)

variable (s : Signal1472 T)
def atPlace1472 (κ : ℝ) (M : ℕ) (Z : ℝ) (v : InfinitePlace K) :=
  raw874 s.g v.embedding s.B κ + mass843 s.B κ / 2 * slack1466 M s.n Z 0 +
  moment859 s.B κ (fun a i => v.embedding (s.g i (centered1470 s.f a))) / (2*Z^2)

theorem block1472 (hk : 0 < κ) (hm : 0 < M) (hz : 0 < Z) :
    ∃ A : Block1162 T, Function.Injective A.col ∧ Set.range A.col = Set.range s.col ∧
      ∀ v, price510 T A κ v v.embedding ≤ s.sector.mass * atPlace1472 s κ M Z v := by
  choose l g li gi lp gq w we wg wL wU wl hc using fun v : InfinitePlace K =>
    centeredPrice1470 s.f s.g v.embedding s.B (Fintype.card_fin s.n).le hm hz hk s.disjoint
  let A : Block1162 T := {
    m := s.n
    pos := s.pos
    col := s.col
    sector := s.sector
    full := s.full
    μ := fun v i => 𝔼 b, v.embedding (s.g i (s.f b))
    link := w
    left := l
    inj := li
    lo := by
      intro v i j h
      rw [s.bands,s.bands] at h
      exact lp v i j (div_lt_div_of_pos_left hk (s.B i).pos h)
    hi := by
      intro v i j h
      rw [s.bands,s.bands] at h
      rw [wg]
      exact gq v i j (div_lt_div_of_pos_left hk (s.B i).hi_pos h)
    lower := wl
    diag := by
      intro v i
      exact ⟨(wL v i).1,by rw [← (wL v i).2]; rfl,
        (wU v i).1,by rw [← (wU v i).2]; rfl⟩ }
  refine ⟨A,s.inject,rfl,fun v => mul_le_mul_of_nonneg_left ?_ s.sector.mass_pos.le⟩
  change charge746 (w v) (fun a i => v.embedding (arg1162 T (s.col i) a) -
      (𝔼 b, v.embedding (s.g i (s.f b)))) +
    tax807 (fun i => κ / (T.band (s.col i)).lo) (fun i => κ / (T.band (s.col i)).hi) (w v) ≤ _
  simp only [s.bands,s.conjugate]
  rw [add_comm]
  exact hc v


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Signal1472
#print axioms Erdos366.Skeleton.Neutral.atPlace1472
#print axioms Erdos366.Skeleton.Neutral.block1472
