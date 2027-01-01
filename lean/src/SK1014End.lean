import SK1013End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K U X D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector) [Finite X] [Nonempty X]
    (A : Env X) (P : Finset Nat.Primes) {F : Type} [Field F]
    (σ : F →+* L.B) [Fintype D] {N : ℕ}
set_option maxHeartbeats 12700000
set_option maxRecDepth 52000

variable (bare : Read L.series (fun _ => A)) (l : Fin (N+1) → D → ℝ)
  (h : Fin N → D → ℝ) (f : Fin N → D → X → F)

theorem sensor1014 [WindowLaws L] (hv : ∀ k i, A.Typed I (f k i))
    (hl : ∀ k i, 0 < l k i) (b : ∀ j, Body (L.series.lab j) X)
    (r : U → ℝ) (H : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (Q : ∀ j, D → Leg (L.series.lab j) (X × (U → alphabet998 L P j)))
    (integral fee : Asymptotic L.U)
    (hp : (bill989 L.series I (alphabet998 L P) (fun k => r k + t)
        (fun j => (Body.tap (L.series.lab j) 0 id + b j).shift (up t))
        (fun j => ∑ i, (Q j i).atSite (up (H+t))) (fun _ => A) - (bare.raise t).cost) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
          ∑ k, (r k+t)) + integral) -
        ((windows1005 I A σ (bare.raise t) l (fun k i => h k i+t) f).cost -
          (bare.raise t).cost) ≤ fee) :
    (rawBill1009 L.series I (alphabet998 L P) r (fun j => Body.tap (L.series.lab j) 0 id + b j)
        (fun j => ∑ i, (Q j i).atSite (up H)) (fun _ => A) - bare.cost) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
          ∑ k, r k) + integral) -
        ((windows1005 I A σ bare l h f).cost - bare.cost) ≤ fee := by
  rw [← fresh999 L I P r]
  refine return1010 L.series I (alphabet998 L P) r
    (fun j => (Body.sep_tap _).add_right (b j)) _ _ _ _ _ _ ht ?_
  rw [windows1013 I A σ bare l h f hv hl ht]
  rw [← fresh999 L I P (fun k => r k + t)] at hp
  simp only [Body.sum_shift,Leg.shift_atSite,← up_add]
  exact hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensor1014
