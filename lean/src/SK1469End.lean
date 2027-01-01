import SK1468End
import SK874End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

open Erdos366.Noise
variable {K D X : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype D] [Fintype X] (g : D → Gal(K/ℚ)) (φ : K →+* ℂ)
    (B : D → Band) {M N : ℕ} {κ Z : ℝ}
local notation "key₀" => (fun i : D => index872 g φ ((),i))

theorem scalar1469 (κ : ℝ) :
    fiberFee859 B κ key₀ (sign872 g φ) = raw874 g φ B κ := by
  rw [flat869,pairs869,raw874]
  congr 3
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h := pair873 g φ B κ ((),i) ((),j)
  simpa only [Prod.mk.injEq,true_and,ite_true,oriented843] using h

variable [DecidableEq D]
theorem place1469 (hN : Fintype.card D ≤ N) (hM : 0 < M) (hz : 0 < Z) (hκ : 0 < κ)
    (ho : ∀ i j, i ≠ j → g i = g j → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo)
    (f : X → K) :
    priced1467 (fun _ => ()) (fun j => κ / (B j).lo) (fun j => κ / (B j).hi)
      (fun a i => φ (g i (f a))) (raw874 g φ B κ +
        mass843 B κ / 2 * slack1466 M N Z 0 +
        moment859 B κ (fun a i => φ (g i (f a))) / (2*Z^2)) := by
  have hu : Function.Surjective key₀ := by
    intro c
    obtain ⟨⟨⟨⟩,i⟩,hi⟩ := onto872 g φ c
    exact ⟨i,hi⟩
  rw [← scalar1469]
  refine indexed1468 key₀ hu
    (fun c => (Fintype.card_subtype_le _).trans hN) hM hz hκ B (sign872 g φ)
      _ _ (fun c x => φ (c.2.val (f x))) ?_ ?_
  · intro i j hij he hs
    exact ho i j hij (same872 g φ he hs).2
  · intro x j
    exact actual872 g φ (fun _ : Unit => f x) ((),j)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalar1469
#print axioms Erdos366.Skeleton.Neutral.place1469
