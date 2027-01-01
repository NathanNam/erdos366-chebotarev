import AE21End
import AE21Transport
import AE21Free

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

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

def Sheared [NeZero P] {n v' P₀ : ℕ} [NeZero n] [NeZero v'] [NeZero P₀]
    {ε : Type} (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n)
    (he : P₀*v' ∣ P*n) (l : List (Fin m))
    (flag : ε → Fin r → 𝓞 E) (w : ε → Plane) (k : List ε) : Prop :=
  let J := Prefix.joined Z I e L d b H U (X ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord (Fin r) (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord (Fin r) (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let G := Prefix.graph Z.series I (up b) (up (b+t)) he (difference X D) l flag w k
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord (Fin r) (Prefix.red E (mul_dvd_mul_left P hs)))
  let rows := fun i => lifted X D (pos i)
  let Mₚ := (joint Z I A e g q L d b U H rows).pull (up b)
    (times (fun _ => Fin r → ModO E (p^L)) P)
  let Gₚ := Prefix.graph Z.series I (up b) (up (b+t)) (dvd_refl (p^L)) (axis E X) l flag w k
  Prefix.triple B M G T = Prefix.pair B M G ∧
  Free A (tag (v := v) e g) rows ∧
  (Prefix.triple B M G T).cap (up b) - B.cap (up b) =
    Mₚ.cap (up b) - ((Mₚ ⊔ Gₚ).cap (up b) - Gₚ.cap (up b))

def InCoordinates (cut : ℕ) : Prop :=
  ∀ H : ℝ, t ≤ H → ∀ L d : ℕ, FitsAt A q H L d →
  ∀ {κ : ℝ} (Z : ScaledModel v κ) (I : Sector), 0 < κ →
  ∀ {r : ℕ} (X : Fin m → Fin r), Function.Injective X →
  ∀ D : Fin m → Fin r → 𝓞 E, (∀ i, Outer X (D i)) →
  ∀ (b : ℝ) (U : List β), (∀ i, i ∈ U) → ∀ s ≥ cut,
  ∀ (P : ℕ) [NeZero P] {n v' P₀ : ℕ} [NeZero n] [NeZero v'] [NeZero P₀]
    (hd : p^L ∣ n) (_hv : v' ∣ n) (hs : p^s ∣ n) (c : ℕ), P = P₀*c → Nat.Coprime c v' →
  ∀ (he : P₀*v' ∣ P*n) {ε : Type} (l : List (Fin m))
    (flag : ε → Fin r → 𝓞 E) (w : ε → Plane) (k : List ε),
  (∀ j ∈ k, ∀ z ∈ I, temp z (up b) ≤ temp z (w j)) →
  (∀ j ∈ k, ∀ z ∈ I, temp z (w j) ≤ temp z (up (b+t))) →
  ∀ c' : ℕ, n = c' * p^L → c'.Coprime (p^L) → p^L ∣ v' →
  (∀ j ∈ k, Outer X (flag j)) →
  Sheared Z I A e g q L d P b U H t pos X D s hd hs he l flag w k



variable [Fintype β]

/-- The original common probe has an exact subtraction on a single
primary tuple. The rows there are (e_i,L_i) and the flag taps see
the selected coordinates and the unchanged outer forms. -/
theorem sheared_conclusion (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ cut : ℕ, 0 < cut ∧ ∀ e : E →+* ℂ_[v.resPrime], InCoordinates A e g q t pos cut := by
  obtain ⟨cut,hpos,hprev⟩ := primary_conclusion A g q t pos h ht
  refine ⟨cut,hpos,?_⟩
  intro e H hH L d hf κ Z I hκ r X hx D ha b U hu s hs P hP n v' P₀ hn hv' hp₀ hd hv hdiv
    c he hcop hbig ε l flag w k hw htop c' hfct hunit hflag hy
  have old := hprev e H hH L d hf Z I hκ X hx b U hu s hs P hd hv hdiv
    c he hcop hbig (difference X D) l flag w k hw htop c' hfct hunit hflag
  exact ⟨old.1,lifted_free A e g pos X D h hx ha,
    old.2.trans (shear_gap Z I A e g q L d P b U H t pos X D l flag w k hx ha hy)⟩

end
end Erdos366.Primary
