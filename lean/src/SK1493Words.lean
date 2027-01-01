import SK1493Change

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
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]
  (p : Plan d G) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (word : Fin p.A ≃ (K → I)) (W₀ : ℝ)
  (D : Mesh) (m : ℕ) (q : K → I → Profile J)
  (A : K → Matrix (Fin (Fintype.card I)) I (𝓞 E))
  (ord : K → I ≃ Fin (Fintype.card I)) (Z : Finset I)
  (hq : ∀ k i, D.Step (q k i)) (hl : ∀ k i g u, q k i g u ≤ m)
  (hA : ∀ k, Function.Bijective (A k).mulVec)
  (hw : ∀ a, p.width a = W₀ + ∑ k, if word a k ∈ Z then -reserveDepth d p₀ G else 0)

def fromWords1493 : Factors1493 d pr G where
  p := p
  width l := commonWidth187 E pr l word W₀
    (widths212 D m q A ord Z (reserveDepth d p₀ G))
  total l := factorFee187 (XZ d p) pr l word W₀ (reserveDepth d p₀ G) Z _
    hw (sums212 D m q A ord Z _ hq hl hA)

omit [IsGalois ℚ E] in
theorem data1493 (M : Rows d) (l : ℕ) :
    tariff1493 d p p₀ M ((fromWords1493 d p p₀ pr word W₀ D m q A ord Z hq hl hA hw).width l) =
      rowWeight228 d p p₀ pr l M word W₀ D m q A ord Z := rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fromWords1493
#print axioms Erdos366.Skeleton.Neutral.data1493
