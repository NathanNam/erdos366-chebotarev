import AI21Peel
import AH21Volume
import AG21Lists

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open MeasureTheory Set
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ) (C : Table A q γ E k) (Y : Table A q γ E m)
variable [Fintype β] [NumberField E] [IsGalois ℚ E]
  (F : Coordinates p E k) (w : Fin k → ℝ)

def onGraph (m : ℕ) (F : Coordinates p E k) : Coordinates p E (m+k) :=
  diagonal (LinearEquiv.refl _ _) F

def leading (u : ℝ) :=
  signedCost (location g q i) (countAt q i) F (C i) (fun j => u*w j)

theorem continuous_leading (h : Valid g q pos D C) :
    Continuous (leading g q i C F w) :=
  (signed_laws _ _ F _ (right_free _ _ _ _ (h i))).2.2.2.1.comp
    (show Continuous (fun u : ℝ => (fun j => u*w j)) from by fun_prop)

def cellPrice (h : Valid g q pos D C) :=
  price (location g q i) (countAt q i) F (C i) (Y i) (right_free _ _ _ _ (h i))

theorem split_point (h : Valid g q pos D C) (U t u : ℝ) (hu : 1 ≤ u)
    (hw : ∀ j, t+w j ≤ U)
    (hg : ∀ j, cellPrice g q pos D i C Y F h ≤ U - (t+w j)) :
    revised g q i (layout m k) C Y (onGraph m F)
      (weights (layout m k) U (fun j => t+w j)) u =
    leading g q i C F w u + u * t * orderSum (countAt q i) := by
  rw [weights,join_append]
  exact peel_shift _ _ F _ _ (right_free _ _ _ _ (h i)) w U t u hu hw hg

end
end Erdos366.HeadBlock
