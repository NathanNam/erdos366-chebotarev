import SK187ShiftLimit
import OAI.NumberTheory.Beal.WindowPrice.Local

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable {C : Type} [Fintype C]
  (r : Readings E C G) (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

/-- Move the starting depth. Every other field, including the output
values, the finite assignment space, and all the markers, stays fixed. -/
def shiftObs187 (t : ℝ) : Readings E C G :=
  { r with floor := fun a => r.floor a + t }

theorem shiftBase187 (t : ℝ) :
    base (shiftObs187 r t) pr l = r.background + r.markers + prefixes r pr l +
      extension r (1 : Matrix C C (𝓞 E)) (fun _ => t) := by
  have hid (i : C) : (1 : Matrix C C (𝓞 E)) i =
      (fun j => if i = j then 1 else 0) := by
    funext j
    exact Matrix.one_apply
  simp only [base,ground,extension,hid,shiftObs187]
  rfl

theorem shiftExt187 (t θ : ℝ) :
    extension (shiftObs187 r t) (1 : Matrix C C (𝓞 E)) (fun _ => θ) =
      extension r (1 : Matrix C C (𝓞 E)) (fun _ => t+θ) := by
  simp only [extension,shiftObs187,add_assoc]
  rfl

/-- For the same test arguments the higher copy supplies the lower one
in every model, so both copies together cost precisely the higher one. -/
theorem shiftAbsorb187 {D : Type} [Fintype D] (M : Matrix D C (𝓞 E))
    (u v : D → ℝ) (huv : ∀ i, u i ≤ v i) (prior : Test E r.env) :
    sys.C.cost (prior + extension r M u + extension r M v) =
      sys.C.cost (prior + extension r M v) := by
  apply sys.C_transfer.cost_congr
  intro L
  have h : (extension r M u).read L ≤ (extension r M v).read L := by
    simp only [extension,Test.read_sum,Test.read_tap]
    refine Finset.sup_mono_fun fun a _ => Finset.sup_mono_fun fun b _ =>
      Finset.sup_mono_fun fun i _ => ?_
    exact Tap.read_mono L _ (add_le_add_right (huv i) _)
  rw [Test.read_add,Test.read_add,Test.read_add,sup_assoc,sup_eq_right.mpr h]

/-- The difference of the costs in the secant estimate agrees with
the original incremental-cost observable at the shifted starting depth.
The starting taps need not be omitted in that observable. -/
theorem shiftIncrement187 (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    increment (shiftObs187 r t) sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => θ) =
      shiftCost187 r sys pr l (t+θ) - shiftCost187 r sys pr l t := by
  rw [increment,shiftExt187,shiftBase187]
  let P := r.background + r.markers + prefixes r pr l
  let M := (1 : Matrix C C (𝓞 E))
  change (sys.C.cost (P + extension r M (fun _ => t) + extension r M (fun _ => t+θ)) -
    sys.C.cost (P + extension r M (fun _ => t))) / ((r.A : ℝ) * batch G * r.out.mass) = _
  rw [shiftAbsorb187 r sys M (fun _ => t) (fun _ => t+θ) (fun _ => le_add_of_nonneg_right hθ) P,
    sub_div]
  rfl

/-- Common-shift estimate directly for the incremental cost, valid
also for a vanishing increment and for a G-dependent increment. -/
theorem shiftTapBound187 (mZ : ℕ) (D₀ : ℝ) (hG : 0 < G) {A c t θ : ℝ}
    (henv : ∀ u : ℝ, |u| ≤ (G:ℝ)^6/2 →
      |shiftCost187 r sys pr l u - (c + u * shiftSlope187 r pr l mZ D₀)| ≤ A)
    (ht : |t| ≤ (G:ℝ)^6/4) (htθ : |t+θ| ≤ (G:ℝ)^6/4) (hθ : 0 ≤ θ) :
    |increment (shiftObs187 r t) sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => θ) -
      θ * shiftSlope187 r pr l mZ D₀| ≤ 8*θ*A/(G:ℝ)^6 := by
  rw [shiftIncrement187 _ _ _ _ _ hθ]
  exact shift187 r sys pr l mZ D₀ hG henv ht htθ hθ

/-- Uniformity for the actual increment form. The index l can cover
all the prefixes through 2G^40, and C can be any retained subalphabet. -/
theorem shiftTaps187 {A : ℕ → ℝ}
    (h : Tendsto (fun G : ℕ => A G / (G:ℝ)) atTop (𝓝 0))
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K]
      (C : Type) [Fintype C] (r : Readings K C G) (sys : WindowPrice.System K)
      (pr : Finset Nat.Primes) (l mZ : ℕ) (D₀ c t θ : ℝ),
      (∀ u : ℝ, |u| ≤ (G:ℝ)^6/2 →
        |shiftCost187 r sys pr l u - (c + u * shiftSlope187 r pr l mZ D₀)| ≤ A G) →
      |t| ≤ T → 0 ≤ θ → θ ≤ T →
      |increment (shiftObs187 r t) sys pr l (1 : Matrix C C (𝓞 K)) (fun _ => θ) -
        θ * shiftSlope187 r pr l mZ D₀| ≤ ε := by
  filter_upwards [shiftUniform187 (shiftRate187 h) hT hε] with G hb
  intro K _ _ C _ r sys pr l mZ D₀ c t θ henv ht hθ hθ'
  rw [shiftIncrement187 _ _ _ _ _ hθ]
  exact hb K C r sys pr l mZ D₀ c t θ henv ht hθ hθ'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shiftObs187
#print axioms Erdos366.Skeleton.Neutral.shiftBase187
#print axioms Erdos366.Skeleton.Neutral.shiftExt187
#print axioms Erdos366.Skeleton.Neutral.shiftAbsorb187
#print axioms Erdos366.Skeleton.Neutral.shiftIncrement187
#print axioms Erdos366.Skeleton.Neutral.shiftTapBound187
#print axioms Erdos366.Skeleton.Neutral.shiftTaps187
