import SK1469End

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
open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

open Erdos366.Noise
variable {K X D : Type} [Field K] [NumberField K] [Fintype X] [Fintype D]

def centered1470 (f : X → K) (x : X) : K :=
  f x - (∑ a, f a)/(Fintype.card X:K)

def variance1470 (f : X → K) : ℝ :=
  𝔼 φ : K →+* ℂ, 𝔼 x, ‖φ (f x) - (𝔼 a, φ (f a))‖^2

omit [NumberField K] in
theorem image1470 (f : X → K) (φ : K →+* ℂ) (x : X) :
    φ (centered1470 f x) = φ (f x) - (𝔼 a, φ (f a)) := by
  simp only [centered1470,map_sub,map_div₀,map_sum,map_natCast,expect_eq_sum_div_card,card_univ]

theorem permute1470 (f : X → K) (g : Gal(K/ℚ)) :
    (𝔼 φ : K →+* ℂ, rmean (fun x => ‖(InfinitePlace.mk φ).embedding
      (g (centered1470 f x))‖^2)) = variance1470 f := by
  rw [mean875]
  simp only [image1470,variance1470]

theorem moment1470 (f : X → K) (g : D → Gal(K/ℚ)) (B : D → Band) (κ : ℝ) :
    (𝔼 φ : K →+* ℂ, moment859 B κ (fun x j =>
      (InfinitePlace.mk φ).embedding (g j (centered1470 f x)))) =
      mass843 B κ * variance1470 f := by
  simp only [moment859,mass843,expect_sum_comm,← mul_expect,permute1470,sum_mul]

theorem average1470 {A : Type} [Fintype A] (f : A → X → K) (g : D → Gal(K/ℚ))
    (B : D → Band) {κ Y : ℝ} (hκ : 0 < κ) (hy : (𝔼 a, variance1470 (f a)) ≤ Y^2) :
    (𝔼 a, 𝔼 φ : K →+* ℂ, moment859 B κ (fun x j =>
      (InfinitePlace.mk φ).embedding (g j (centered1470 (f a) x)))) ≤
      mass843 B κ * Y^2 := by
  simp only [moment1470,← mul_expect]
  refine mul_le_mul_of_nonneg_left hy (sum_nonneg fun i _ => ?_)
  exact sub_nonneg.mpr (div_lt_div_of_pos_left hκ (B i).pos (B i).lt).le

variable [IsGalois ℚ K] [DecidableEq D]
theorem centeredPrice1470 {M N : ℕ} {κ Z : ℝ} (f : X → K) (g : D → Gal(K/ℚ))
    (φ : K →+* ℂ) (B : D → Band) (hN : Fintype.card D ≤ N)
    (hM : 0 < M) (hz : 0 < Z) (hκ : 0 < κ)
    (ho : ∀ i j, i ≠ j → g i = g j → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo) :
    priced1467 (fun _ => ()) (fun j => κ / (B j).lo) (fun j => κ / (B j).hi)
      (fun a i => φ (g i (f a)) - (𝔼 b, φ (g i (f b)))) (raw874 g φ B κ +
        mass843 B κ / 2 * slack1466 M N Z 0 +
        moment859 B κ (fun a i => φ (g i (centered1470 f a))) / (2*Z^2)) := by
  have h (a : X) (i : D) : φ (g i (centered1470 f a)) =
      φ (g i (f a)) - (𝔼 b, φ (g i (f b))) :=
    image1470 f (φ.comp (g i).toRingHom) a
  simpa only [h] using place1469 g φ B hN hM hz hκ ho (centered1470 f)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.centered1470
#print axioms Erdos366.Skeleton.Neutral.variance1470
#print axioms Erdos366.Skeleton.Neutral.image1470
#print axioms Erdos366.Skeleton.Neutral.permute1470
#print axioms Erdos366.Skeleton.Neutral.moment1470
#print axioms Erdos366.Skeleton.Neutral.average1470
#print axioms Erdos366.Skeleton.Neutral.centeredPrice1470
