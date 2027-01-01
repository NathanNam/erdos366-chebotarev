import AD21Ambient

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

/-- Equality of the two common probes and the exact subtraction,
prior to evaluating the remaining conditional increment. The prefix
modulus P need not divide n. -/
def Conclusion [NeZero P] {n v' P₀ : ℕ} [NeZero n] [NeZero v'] [NeZero P₀]
    {ρ ε : Type} (s : ℕ) (hd : p^L ∣ n) (hv : v' ∣ n) (hs : p^s ∣ n)
    (he : P₀*v' ∣ P*n) (forms : ρ → α → 𝓞 E) (l : List ρ)
    (flag : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε) : Prop :=
  let J := Prefix.joined Z I e L d b H U (x ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord α (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord α (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let G := Prefix.graph Z.series I (up b) (up (b+t)) he forms l flag w k
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord α (Prefix.red E (mul_dvd_mul_left P hs)))
  let M' := (J.pull (up b) (fun _ => Prefix.coord α (Prefix.red E hd))).pull
    (up b) (times (fun _ => α → ModO E n) P)
  let G' := Prefix.graph Z.series I (up b) (up (b+t)) hv forms l flag w k
  Prefix.triple B M G T = Prefix.pair B M G ∧
  (Prefix.triple B M G T).cap (up b) - B.cap (up b) =
    (J.pull (up b) (times (fun _ => α → ModO E (p^L)) P)).cap (up b) -
    ((M' ⊔ G').cap (up b) - G'.cap (up b))

def Above (cut : ℕ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∀ L d : ℕ, FitsAt A q H L d →
  ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ {α : Type} [Fintype α] (x : Fin m → α), Function.Injective x →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P : ℕ) [NeZero P] {n v' P₀ : ℕ} [NeZero n] [NeZero v'] [NeZero P₀]
    (hd : p^L ∣ n) (hv : v' ∣ n) (hs : p^s ∣ n) (c : ℕ), P = P₀*c → Nat.Coprime c v' →
  ∀ (he : P₀*v' ∣ P*n) {ρ ε : Type} (forms : ρ → α → 𝓞 E) (l : List ρ)
    (flag : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε),
  (∀ j ∈ k, ∀ z ∈ I, temp z (up b) ≤ temp z (w j)) →
  (∀ j ∈ k, ∀ z ∈ I, temp z (w j) ≤ temp z (up (b+t))) →
  Conclusion Z I A e g q L d P b U H t pos x s hd hv hs he forms l flag w k

theorem above_prefix {cut : ℕ} (ht : 0 ≤ t) (hc : DigitBound A e g q t pos cut) :
    Above A e g q t pos cut := by
  intro H hH L d hf κ Z I hκ α f x hx b U hu s hs P hP n v' P₀ hn hv' hp₀ hd hv hdiv
    c he hcop hbig ρ ε rows l flag w k hw htop
  have hk := hc H (ht.trans hH) L d hf Z I hκ x hx b U hu s hs
  have h₀ : ∀ z ∈ I, temp z (up b) ≤ temp z (up (b+t)) := by simp [ht]
  have h₁ : ∀ z ∈ I, temp z (up (b+t)) ≤ temp z (up (b+H)) := by simp [hH]
  exact Prefix.actual Z I e L d P b H U (x ∘ pos) (fun _ => A) (fun _ => g)
    (fun _ => q) (fun i => [i]) (up (b+t)) hd hv hdiv c he hcop hbig rows l flag w k
    hκ (ht.trans hH) (fun _ _ => hf) h₀ h₁ hw htop hk

end
end Erdos366.Depth
