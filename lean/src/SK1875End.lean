import SK1873End
import SK1761End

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tr : Tree L Unit}
    {k u : ℕ}
omit [IsGalois ℚ E] in

theorem historyMean1875 (B : Board L E G k u) (s : Signs G k) (j : Picks G)
    {P₀ : Supply1856 B} {t : Fin (lengthOf B) → ℝ} (F : Update1843 G δ tag I tr)
    (M : Factors1856 B) (valid : ∀ m q, Safe1842 m q → Added1837 m q (F m q)) (rates : Rates1856 B P₀ t M)
    (bal : ∀ a r l, (∑ d, log (Fintype.card (M a r d l).A)) =
        ∑ d, log (Fintype.card (Residue (M a r d l).toMultiplier)))
    {V : ℝ} (one : 1 ≤ V) (fixed : log (fieldCost E) ≤ V)
    (hv : Erdos366.GroupOrder.top k (log G) ≤ V)
    (f : Frame G δ Unit tag I tr) (i : L) (N : ℕ) (hn : N ≤ G)
    {w : ℝ} (p : Erdos366.MomentProof.LogPrices E w (log G) ((fromFrame1505 f).leaf.L i)) :
    let g := frames1857 B s F M f N
    frameMean1761 g i ≤
      (exp ((bits1547 g i - bits1547 f i) / (finrank ℚ E:ℝ)) *
       exp (w + (GainLink.fieldDisc E - log (2*π*exp 1))/2 + 3*Erdos366.MomentProof.bump (log G)) +
       exp (Erdos366.Paths.heightAt V (clock B s N)))^2 := by
  exact energy1761 (exp_pos _).le (exp_pos _)
    (history1873 B s j F M valid rates bal one fixed hv f i N hn) (base1761 f i p)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.historyMean1875
