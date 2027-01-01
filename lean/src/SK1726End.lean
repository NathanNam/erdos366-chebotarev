import SK1721End
import SK1708End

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.RingGate Finset
open scoped NumberField BigOperators
set_option maxHeartbeats 990000
set_option maxRecDepth 18500
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {A : Type} [Fintype A] (u : Readings E A G)
  (α : Fin u.A) (b : Fin (batch G))

omit [IsGalois ℚ E] in
theorem weightedTyped1726 {C : Type} [CommRing C] (φ : 𝓞 E →+* C) (c : A → C) :
    u.env.Typed u.out (fun y => ∑ j, c j * φ (signal u α b (ident1615 E A j) y)) := by
  intro y y' hy
  exact sum_congr rfl fun j _ => by rw [typed1721 u α b (ident1615 E A j) hy]

omit [IsGalois ℚ E] in
theorem weightedTap1726 {C : Type} [CommRing C] (φ : 𝓞 E →+* C) (c : A → C)
    (pr : Finset Nat.Primes) (l : ℕ) (s : ℝ) :
    Read.tap (up (u.floor α + s))
      (fun _ y => ∑ j, c j * φ (signal u α b (ident1615 E A j) y)) ≤
      (middle1638 u pr l s).read Z := by
  refine Read.le_iff.mpr fun W y hy => World.sees_tap.mpr ⟨hy.assigns,?_⟩
  have hi : W.At (up (u.floor α + s))
      (fun k ω (j : A) => signal u α b (ident1615 E A j) (y k ω)) :=
    World.at_pi.mpr fun j => (World.sees_tap.mp (hy.mono (middle1721 u pr l Z α b s j))).2
  refine hi.of_factors (.of_forall fun k ω ω' h => sum_congr rfl fun j _ => ?_)
  exact congrArg (fun t => c j * φ t) (congrFun h j)

theorem weightedJet1726 {q r s : ℕ} (g : Gal(E/ℚ)) (D : Band)
    (c : A → ModO E (v.resPrime.val^r)) (pr : Finset Nat.Primes) (l : ℕ)
    (z : ℝ) (hκ : 0 < κ) (hz : 0 ≤ u.floor α + z) :
    (arithmetic Z u.out (incl v) g 0 q r s (D.up 0 (u.floor α+z))).read
      (fun _ y => ∑ j, c j * modO (v.resPrime.val^r) (signal u α b (ident1615 E A j) y)) ≤
      (middle1638 u pr l z).read Z := by
  have hu : arithmetic Z u.out (incl v) g 0 q r s (D.up 0 (u.floor α+z)) ≤
      Probe.tap (up (u.floor α + z)) := by
    have hle := Erdos366.Tile.upper Z u.out (incl v) g 0 q r s hκ (D.window_up 0 (u.floor α + z)) hz
      (Eventually.of_forall fun t => by
        by_cases h : t ∈ D
        · rw [D.up_of_mem _ _ h,max_eq_right hz]
        · rwa [D.up_of_notMem _ _ h])
    rwa [zero_add] at hle
  have ht := weightedTyped1726 u α b (modO (v.resPrime.val^r)) c
  refine (Probe.read_mono (.of_forall fun _ => ht) hu).trans ?_
  rw [Probe.read_tap (.of_forall fun _ => ht)]
  exact weightedTap1726 Z u α b _ c pr l z

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weightedTyped1726
#print axioms Erdos366.Skeleton.Neutral.weightedTap1726
#print axioms Erdos366.Skeleton.Neutral.weightedJet1726
