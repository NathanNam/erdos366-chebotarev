import AH21Volume
import AG21End

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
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
variable (t : ℝ)

variable (pos : β → Fin m)

open Erdos366.Depth
open Erdos366.Primary Erdos366.BlockFlag
open Erdos366.Fibres
open scoped TensorProduct
variable [Fintype β] {k r : ℕ}

variable (π : Layout m k r) (D : Fin m → Fin k → 𝓞 E) (w : Fin k → ℝ)
    (sep : Separate A g pos) {cut : ℕ} {C : ℝ}


/-- The common reading and its excess capacity after applying a supplied
filtered change of outer rows. Earlier coordinates are constructed. -/
def Adjusted [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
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
  Prefix.triple B M G T = Prefix.pair B M G ∧
  ∀ {γ : Type} [Fintype γ] (color : ℝ → γ), (∀ y, MeasurableSet {u | color u = y}) →
    ∀ C : Table A q γ E k, Valid (tag (v := v) e g) q pos D C →
    ∃! Y : Table A q γ E m, Paired (tag (v := v) e g) q pos D C Y ∧
    (Prefix.triple B M G T).cap (up b) - B.cap (up b) =
      BProbe.scale Z.U I (changedVolume (tag (v := v) e g) q π C Y F (weights π t w) color -
        determinantCost (tag (v := v) e g) q pos D C color - contact_total A e g q pos sep)

theorem adjust [NeZero P] {n Q : ℕ} [NeZero n] [NeZero Q]
    (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n) (he : Q ∣ P*n)
    (N : Mat k (ModO E Q)) (F : Coordinates v.resPrime E r)
    (h : Gap Z I A e g q L d P b U H t pos π D w sep s hd hs he N F) :
    Adjusted Z I A e g q L d P b U H t pos π D w sep s hd hs he N F := by
  refine ⟨h.1,?_⟩
  intro γ inst color hc C hv
  obtain ⟨hf,heq⟩ := h.2
  obtain ⟨Y,ha,hu⟩ := table_exists (tag (v := v) e g) q pos D C hv
  refine ⟨Y,⟨ha,heq.trans ?_⟩,fun y hy => hu y hy.1⟩
  have hvol := volume_change (tag (v := v) e g) q pos D π C Y F
    (weights π t w) color hc hf hv ha
  exact congrArg (fun x => BProbe.scale Z.U I (x - contact_total A e g q pos sep)) hvol

end
end Erdos366.GraphLift
