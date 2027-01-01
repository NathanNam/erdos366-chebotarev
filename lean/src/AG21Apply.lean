import AG21Action
import AG21Lift
import AG21Primes

namespace Erdos366.BlockFlag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

open Erdos366.Depth
open Erdos366.Primary
open Erdos366.Fibres
open scoped TensorProduct
variable [Fintype β] {k r : ℕ}

variable (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E) (w : Fin k → ℝ)
    (sep : Separate A g pos) {cut : ℕ} {C : ℝ}

/-- The conclusion on the actual reduced outer tuple. No choice of
lift enters the graph taps. Q is the flag modulus, not the common probe. -/
def Gap [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat k (ModO E Q)) (F : Coordinates v.resPrime E r) : Prop :=
  let J := Prefix.joined Z I e L d b H U (left π ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord (Fin r) (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord (Fin r) (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let G := Prefix.forms Z.series I (up b) (dvd_refl (P*n))
      (difference (left π) (fun i => pad π (D i))) (fun _ => up (b+t)) Finset.univ.toList ⊔
    tapsAt π he Z.series I (up b) (fun j => up (b+w j)) N Finset.univ.toList
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord (Fin r) (Prefix.red E (mul_dvd_mul_left P hs)))
  let rows := fun i => lifted (left π) (fun i => pad π (D i)) (pos i)
  Prefix.triple B M G T = Prefix.pair B M G ∧
  ∃ hb : Free A (tag (v := v) e g) rows,
  (Prefix.triple B M G T).cap (up b) - B.cap (up b) =
    BProbe.scale Z.U I ((∫ u in Cells.base v.resPrime,
      Transport.cost (data A (tag (v := v) e g) q rows hb) F (weights π t w) u / u^2) -
        contact_total A e g q pos sep)

variable (ht : 0 ≤ t) (hh : PortalAt A e g q t pos sep cut C)
    (hH : High v.resPrime C P H) (hf : Available A q H L d) (hκ : 0 < κ)
    (hu : ∀ i, i ∈ U) (hw : ∀ j, 0 ≤ w j) (hle : ∀ j, w j ≤ t)

include ht hh hH hf hκ hu hw hle in
theorem represented [NeZero P] {n v' P₀ Q : ℕ} [NeZero n] [NeZero v'] [NeZero P₀] [NeZero Q]
    (s : ℕ) (hs : cut ≤ s) (hd : p^L ∣ n) (hv : v' ∣ n) (hsn : p^s ∣ n)
    (c : ℕ) (hp : P = P₀*c) (hc : Nat.Coprime c v') (hQ : Q = P₀*v') (he : Q ∣ P*n)
    (c' : ℕ) (hn : n = c' * p^L) (hc' : c'.Coprime (p^L)) (hy : p^L ∣ v')
    (M : Mat k (𝓞 E)) (F : Coordinates v.resPrime E r)
    (hm : RepresentsFlag v.resPrime F L (block π M)) :
    Gap Z I A e g q L d P b U H t pos π D w sep s hd hsn he (M.map (modO Q)) F := by
  subst Q
  have hr := weight_range π t w ht hw hle
  have h := hh H L d hf Z I hκ (left π) (left_inj π)
    (fun i => pad π (D i)) (fun i => pad_outer π (D i)) b U hu s hs P hd hv hsn c hp hc he
    Finset.univ.toList (outerRows π M) (fun j => up (b+w j)) Finset.univ.toList
    (fun j _ z _ => by simp [hw j]) (fun j _ z _ => by simp [hle j])
    c' hn hc' hy (fun j _ => outer_vanish π M j) (block π M) F (weights π t w)
    hH (fun i => (hr i).1) (fun i => (hr i).2) hm (weighted_lists π t w M b)
  unfold WithContacts Prefix.graph at h
  rw [taps_agree] at h
  exact h

end
end Erdos366.BlockFlag
