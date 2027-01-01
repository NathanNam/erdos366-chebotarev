import AC21Jets
import AC21Reduce

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

open NumberField
variable {E : Type} [Field E] [NumberField E] {P d n : ℕ} [NeZero P] [NeZero n] [NeZero d]
  {α : Type} [Fintype α] {δ : Type}

open Erdos366.Diagonal
variable {ε : Type} {v s P₀ : ℕ} [NeZero v] [NeZero s] [NeZero P₀]
  (U H : Plane) (hd : d ∣ n) (hv : v ∣ n) (hs : s ∣ n)
  (c : ℕ) (hp : P = P₀*c) (hc : Nat.Coprime c v) (hv' : P₀*v ∣ P*n)
  (a : δ → α → 𝓞 E) (l : List δ) (g : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε)
  (J : Probe S I (fun _ => α → ModO E d))
  (hb : ∀ z ∈ I, temp z b ≤ temp z U)
  (ht : ∀ z ∈ I, temp z U ≤ temp z H)
  (hw : ∀ j ∈ k, ∀ z ∈ I, temp z b ≤ temp z (w j))
  (hu : ∀ j ∈ k, ∀ z ∈ I, temp z (w j) ≤ temp z U)
  (hj : J ≤ Probe.tap H)

local notation "bb" => known S I b H (coord α (red E (dvd_mul_right P n)))
local notation "MM" => J.pull b (fun _ => coord α (red E (dvd_mul_of_dvd_right hd P)))
local notation "AA" => graph S I b U hv' a l g w k
local notation "TT" => known S I b U (coord α (red E (mul_dvd_mul_left P hs)))
local notation "mm" => J.pull b (fun _ => coord α (red E hd))
local notation "aa" => graph S I b U hv a l g w k
local notation "tt" => known S I b U (coord α (red E hs))
local notation "via" => (fun _ : ι => coord α (embed E P n))
local notation "scaleP" => (times (fun _ => α → ModO E n) P)

include hb ht hw hu hp hc hj in
/-- Test the annihilator at precision d alone. In the application d is p^L
and s is p^l. Their relative order is immaterial for this implication. -/
theorem portal
    (floorJ : Probe.tap b ≤ J)
    (stable : J.pull b (times (fun _ => α → ModO E d) P) ≤ J)
    (kill : (J ⊓ Probe.tap U).pull b (times (fun _ => α → ModO E d) s) ≤ Probe.tap b) :
    triple bb MM AA TT = pair bb MM AA ∧
    (triple bb MM AA TT).cap b - (bb).cap b =
      ((mm).pull b scaleP).cap b - ((((mm).pull b scaleP) ⊔ aa).cap b - (aa).cap b) := by
  apply after_killing b U H hd hv hs c hp hc hv' a l g w k J hb ht hw hu hj stable
  rw [meet_reduction b U hd J hb floorJ,Scalar.times_natural]
  exact (Probe.pull_mono _ kill).trans_eq (Probe.pull_tap _ _)

omit [NeZero P] in
/-- The scaled cost in the first term can be computed at the chosen
precision. Surjectivity is sufficient here. -/
theorem scaled_price :
    ((mm).pull b scaleP).cap b = (J.pull b (times (fun _ => α → ModO E d) P)).cap b :=
  Scalar.times_cap b P J _ (Eventually.of_forall fun _ =>
    coord_onto _ _ (OAI.NumberTheory.Beal.Jets.surj_reduce hd))

end
end Erdos366.Prefix
