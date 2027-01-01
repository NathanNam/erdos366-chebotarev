import AE21Scale
import AD21End

namespace Erdos366.Primary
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

open Erdos366.Depth

def Reduced [NeZero P] {n v' P₀ : ℕ} [NeZero n] [NeZero v'] [NeZero P₀]
    {ρ ε : Type} (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n)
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
  let Mₚ := J.pull (up b) (times (fun _ => α → ModO E (p^L)) P)
  let Gₚ := Prefix.graph Z.series I (up b) (up (b+t)) (dvd_refl (p^L)) forms l flag w k
  Prefix.triple B M G T = Prefix.pair B M G ∧
  (Prefix.triple B M G T).cap (up b) - B.cap (up b) = (Mₚ ⊓ Gₚ).cap (up b)

def OnPrimary (cut : ℕ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∀ L d : ℕ, FitsAt A q H L d →
  ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ {α : Type} [Fintype α] (x : Fin m → α), Function.Injective x →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P : ℕ) [NeZero P] {n v' P₀ : ℕ} [NeZero n] [NeZero v'] [NeZero P₀]
    (hd : p^L ∣ n) (_hv : v' ∣ n) (hs : p^s ∣ n) (c : ℕ), P = P₀*c → Nat.Coprime c v' →
  ∀ (he : P₀*v' ∣ P*n) {ρ ε : Type} (forms : ρ → α → 𝓞 E) (l : List ρ)
    (flag : ε → α → 𝓞 E) (w : ε → Plane) (k : List ε),
  (∀ j ∈ k, ∀ z ∈ I, temp z (up b) ≤ temp z (w j)) →
  (∀ j ∈ k, ∀ z ∈ I, temp z (w j) ≤ temp z (up (b+t))) →
  ∀ c' : ℕ, n = c' * p^L → c'.Coprime (p^L) → p^L ∣ v' →
  Reduced Z I A e g q L d P b U H t pos x s hd hs he forms l flag w k


variable [Fintype β]

/-- Common probe equality and its capacity as a single meet on the
p-primary tuple. Select L to be the full p-adic precision of n. -/
theorem primary_conclusion (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ cut : ℕ, 0 < cut ∧ ∀ e : E →+* ℂ_[v.resPrime], OnPrimary A e g q t pos cut := by
  obtain ⟨cut,hpos,hprev⟩ := first_conclusion A g q t pos h ht
  refine ⟨cut,hpos,?_⟩
  intro e H hH L d hf κ Z I hκ α f x hx b U hu s hs P hP n v' P₀ hn hv' hp₀ hd hv hdiv
    c he hcop hbig ρ ε rows l flag w k hw htop c' hfct hunit hflag
  have old := hprev e H hH L d hf Z I hκ x hx b U hu s hs P hd hv hdiv
    c he hcop hbig rows l flag w k hw htop
  have h₀ : ∀ z ∈ I, temp z (up b) ≤ temp z (up (b+t)) := by simp [ht]
  exact ⟨old.1,old.2.trans (scaled_gap (up b) (up (b+t)) c' hfct hunit hd hv hflag
    rows l flag w k _ h₀ hw P)⟩

end
end Erdos366.Primary
