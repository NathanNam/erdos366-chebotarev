import SK1599End
import SK212Fixed
import SK242Marks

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


open Global366.GainLink.Packet
omit [IsGalois ℚ E]
set_option maxHeartbeats 1100000
set_option maxRecDepth 12500

theorem balance1614 {I : Type} [Fintype I] (s H b u : ℝ)
    (g J r h : I → ℝ) (total : ∑ i, (g i - J i) = -u) :
    s * H * b + (∑ i, h i * (b + g i - J i)) +
      (∑ i, (H - h i) * (b + (g i + r i))) =
    H * (((Fintype.card I : ℝ) + s) * b - u) +
      ∑ i, (H - h i) * (J i + r i) := by
  have step (i : I) :
      h i * (b + g i - J i) + (H - h i) * (b + (g i + r i)) =
      H * (b + (g i - J i)) + (H - h i) * (J i + r i) := by ring
  rw [add_assoc,← Finset.sum_add_distrib]
  simp_rw [step]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,total,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

local notation "Y₀" => Extra (Padded d)

def delta1614 (M : Rows d) (q : Fin (Count d) → ℕ) (H : ℝ) (h : Fin (Count d) → ℝ) :=
  ∑ i, (H-h i) * (deduction d M i + (Module.finrank ℚ E : ℝ) * Real.log (q i))

theorem two1614 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (l : ℕ)
    (p : Plan (blank1593 d Y₀) G)
    (M : Rows d) (hm : Function.Bijective M.mulVec)
    (q : Fin (Count d) → ℕ) (H : ℝ) (h : Fin (Count d) → ℝ) :
    let u := restrictTo (blank1593 d Y₀) p (spare1595 d Y₀)
    let s : Alphabet d → ℝ := factors (scaledMass d) (reserveDepth d p₀ G)
    (Fintype.card Y₀ : ℝ) * H * fee u pr l +
      prediction d (XZ d (retain1595 d Y₀ p)) p₀ pr l M h +
      (∑ i, (H-h i) * (fee u pr l + (gamma M s (· < ·) i +
        (Module.finrank ℚ E : ℝ) * Real.log (q i)))) =
    H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) +
      delta1614 d M q H h := by
  intro u s
  let g := gamma M s (· < ·)
  let r := fun i => (Module.finrank ℚ E : ℝ) * Real.log (q i)
  have total : ∑ i, (g i - deduction d M i) =
      -((Fintype.card (Current d) : ℝ) * Module.finrank ℚ E * reserveDepth d p₀ G) := by
    refine (fixed212 d p₀ G M hm).trans ?_
    ring
  have hsum : Fintype.card (Alphabet d ⊕ Y₀) = Fintype.card (Alphabet d) + Fintype.card Y₀ :=
    Fintype.card_sum
  have size : (Fintype.card (Fin (Count d)) : ℝ) + Fintype.card Y₀ =
      (Fintype.card (Alphabet d ⊕ Y₀) : ℝ) := by
    rw [hsum,Nat.cast_add,Fintype.card_fin]
  have result := balance1614 (Fintype.card Y₀) H (fee u pr l)
    ((Fintype.card (Current d) : ℝ) * Module.finrank ℚ E * reserveDepth d p₀ G)
    g (deduction d M) r h total
  rw [size] at result
  exact result

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.balance1614
#print axioms Erdos366.Skeleton.Neutral.delta1614
#print axioms Erdos366.Skeleton.Neutral.two1614
