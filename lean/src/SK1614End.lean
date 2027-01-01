import SK1614Two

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
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
local notation "Y₀" => Extra (Padded d)

theorem mean1614 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (p : Plan (blank1593 d Y₀) G)
    (M : Rows d) (hm : Function.Bijective M.mulVec)
    (q : Fin (Count d) → ℕ) (H : ℝ) (h : Fin (Count d) → ℝ)
    (Y F R : ℕ → ℝ) {a b c : ℝ} (hg : 0 < G) :
    let u := restrictTo (blank1593 d Y₀) p (spare1595 d Y₀)
    let s : Alphabet d → ℝ := factors (scaledMass d) (reserveDepth d p₀ G)
    (prefixMean G fun l => Y l - (Fintype.card Y₀ : ℝ) * H * fee u pr l) ≤ a →
    (prefixMean G fun l => F l - prediction d (XZ d (retain1595 d Y₀ p)) p₀ pr l M h) ≤ b →
    (prefixMean G fun l => R l - ∑ i, (H-h i) * (fee u pr l + (gamma M s (· < ·) i +
      (Module.finrank ℚ E : ℝ) * Real.log (q i)))) ≤ c →
    (prefixMean G fun l => Y l + F l + R l -
      H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G)) ≤
      delta1614 d M q H h + (a + b + c) := by
  intro u s hy hf hr
  let fy := fun l => Y l - (Fintype.card Y₀ : ℝ) * H * fee u pr l
  let ff := fun l => F l - prediction d (XZ d (retain1595 d Y₀ p)) p₀ pr l M h
  let fr := fun l => R l - ∑ i, (H-h i) * (fee u pr l + (gamma M s (· < ·) i +
      (Module.finrank ℚ E : ℝ) * Real.log (q i)))
  have record (l : ℕ) : Y l + F l + R l -
      H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) =
      delta1614 d M q H h + (fy l + ff l + fr l) := by
    have eq := two1614 d p₀ pr l p M hm q H h
    change _ = H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) +
      delta1614 d M q H h at eq
    dsimp only [fy,ff,fr]
    linarith only [eq]
  simp_rw [record]
  rw [levelMeanAdd187,levelMeanConst187 hg,levelMeanAdd187,levelMeanAdd187]
  exact add_le_add le_rfl (add_le_add (add_le_add hy hf) hr)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mean1614
