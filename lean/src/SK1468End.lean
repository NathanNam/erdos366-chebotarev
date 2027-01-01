import SK1467End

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
variable {X C D I : Type} [Fintype X] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {M N : ℕ} {κ Z : ℝ}

omit [DecidableEq C] in
theorem affine1468 (r V : C → ℝ) (M N : ℕ) (Z : ℝ) :
    (∑ c, r c/2 * slack1466 M N Z (V c)) =
    (∑ c, r c)/2 * slack1466 M N Z 0 + (∑ c, r c * V c)/(2*Z^2) := by
  rw [Finset.sum_div,sum_mul,Finset.sum_div,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold slack1466
  ring

theorem indexed1468 (u : D → C) (hu : Function.Surjective u) (hn : ∀ i, Fintype.card {j : D // u j = i} ≤ N)
    (hM : 0 < M) (hz : 0 < Z) (hκ : 0 < κ)
    (B : D → Band) (R : D → Prop) (e : D → I) (w : X → D → ℂ) (f : C → X → ℂ)
    (ho : ∀ i j, i ≠ j → u i = u j → (R i ↔ R j) →
      (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo)
    (hf : ∀ x j, w x j = if R j then star (f (u j) x) else f (u j) x) :
    priced1467 e (fun j => κ / (B j).lo) (fun j => κ / (B j).hi) w
      (fiberFee859 B κ u R + mass843 B κ / 2 * slack1466 M N Z 0 +
        moment859 B κ w / (2*Z^2)) := by
  let k := fun i => Fintype.card {j : D // u j = i} - 1
  have hk (i : C) : Fintype.card {j : D // u j = i} = k i+1 := by
    obtain ⟨j,hj⟩ := hu i
    have hp := Fintype.card_pos_iff.mpr (show Nonempty {j : D // u j = i} from ⟨⟨j,hj⟩⟩)
    unfold k
    omega
  obtain ⟨σ,s,hp,hq,hi,hx,hr,ha⟩ := indexed859 B κ u R hk hκ ho
  have h := simultaneous1467 hM σ s (fun c => Nat.succ_pos _) (fun c => (hk c).ge.trans (hn c))
    (fun j => κ / (B j).lo) (fun j => κ / (B j).hi) e f w
    (fun c j => (hp c j).symm) (fun c j => (hq c j).symm)
    (fun c a i => by rw [hf,hi,hx]) hz
  have hw := weighted859 B κ u R w f hf
  simp only [sub_zero] at hw
  rw [sum_add_distrib,ha,affine1468] at h
  simp only [hr,hw,mass859] at h
  rwa [← add_assoc] at h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.affine1468
#print axioms Erdos366.Skeleton.Neutral.indexed1468
