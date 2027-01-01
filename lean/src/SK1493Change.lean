import SK1493Actual
import SK1493Forecast
import SK187MixTest
import SK187Link
import SK187Plan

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

structure Factors1493 (pr : Finset Nat.Primes) (G : ℕ) where
  p : Plan d G
  width : ℕ → Fin p.A → ℝ
  total : ∀ l, ∑ a, width l a = (p.A:ℝ) * fee (XZ d p) pr l

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (q : Factors1493 d pr G) (M : Rows d) (h : Fin (Count d) → ℝ)

def net1493 (l : ℕ) :=
  let p := q.p
  let u : Fin p.A × Fin (Count d) → ℝ := fun z => p.floor z.1 + h z.2
  value228 (XZ d p) sys pr l M (debit228 d p id sys pr l) u -
    linear203 (tariff1493 d p p₀ M (q.width l)) 0 u

def score1493 := prefixMean G (net1493 d sys p₀ pr q M h)

def basal1493 := score1493 d sys p₀ pr q (reserveRows187 d) 0

omit [IsGalois ℚ E] in
theorem difference1493 (hm : Function.Bijective M.mulVec) (hh : ∀ i, 0 ≤ h i) :
    discrepancy d (XZ d q.p) sys p₀ pr M h =
      score1493 d sys p₀ pr q M h - basal1493 d sys p₀ pr q := by
  unfold discrepancy basal1493 score1493
  rw [← levelMeanSub187]
  refine congrArg (prefixMean G) (funext fun l => ?_)
  rw [actual1493 d q.p sys pr l M (reserveRows187 d) hm (reserveBij187 d) h hh,
      predicted1493 d q.p p₀ pr l M (reserveRows187 d) hm (reserveBij187 d)
        (q.width l) (q.total l) h]
  dsimp only [net1493]
  exact (show ∀ a b c t : ℝ, (a-b)-(c-t)=(a-c)-(b-t) from by
    intros
    ring) _ _ _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Factors1493
#print axioms Erdos366.Skeleton.Neutral.net1493
#print axioms Erdos366.Skeleton.Neutral.score1493
#print axioms Erdos366.Skeleton.Neutral.basal1493
#print axioms Erdos366.Skeleton.Neutral.difference1493
