import AF21Bound

namespace Erdos366.Fibres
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
open Erdos366.Primary

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

variable [Fintype β]

def Stabilized [NeZero P] {n v' P₀ : ℕ} [NeZero n] [NeZero v'] [NeZero P₀]
    {ε : Type} (s : ℕ) (hd : p^L ∣ n) (hs : p^s ∣ n)
    (he : P₀*v' ∣ P*n) (l : List (Fin m))
    (flag : ε → Fin r → 𝓞 E) (w : ε → Plane) (k : List ε)
    (F : Coordinates v.resPrime E r) (h : Fin r → ℝ) : Prop :=
  let J := Prefix.joined Z I e L d b H U (X ∘ pos) (fun _ => A)
    (fun _ => g) (fun _ => q) (fun i => [i])
  let B := Prefix.known Z.series I (up b) (up (b+H))
    (Prefix.coord (Fin r) (Prefix.red E (dvd_mul_right P n)))
  let M := J.pull (up b) (fun _ => Prefix.coord (Fin r) (Prefix.red E (dvd_mul_of_dvd_right hd P)))
  let G := Prefix.graph Z.series I (up b) (up (b+t)) he (difference X D) l flag w k
  let T := Prefix.known Z.series I (up b) (up (b+t))
    (Prefix.coord (Fin r) (Prefix.red E (mul_dvd_mul_left P hs)))
  let rows := fun i => lifted X D (pos i)
  Prefix.triple B M G T = Prefix.pair B M G ∧
  ∃ hb : Free A (tag (v := v) e g) rows,
  (Prefix.triple B M G T).cap (up b) - B.cap (up b) =
    BProbe.scale Z.U I ((∫ u in Cells.base v.resPrime,
      Transport.cost (data A (tag (v := v) e g) q rows hb) F h u / u^2) -
        scalar_sum A (tag (v := v) e g) q pos)

def AtLargeDepth (cut : ℕ) (C : ℝ) : Prop :=
  ∀ H : ℝ, ∀ L d : ℕ, Available A q H L d →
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
  ∀ (M : Matrix (Fin r) (Fin r) (𝓞 E)) (F : Coordinates v.resPrime E r) (h : Fin r → ℝ),
  High v.resPrime C P H → (∀ j, 0 ≤ h j) → (∀ j, h j ≤ t) → RepresentsFlag v.resPrime F L M →
  Lists X flag w k M (fun j => up (b+h j)) (up (b+t)) l →
  Stabilized Z I A e g q L d P b U H t pos X D s hd hs he l flag w k F h

/-- The digit cutoff and real threshold are independent of the initial
embedding, multiplier, ambient dimension, graph rows, basis and allowed
weights. The finite representatives and matching lists are still inputs. -/
theorem stable_conclusion (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ (cut : ℕ) (C : ℝ), 0 < cut ∧ t < C ∧
      ∀ e : E →+* ℂ_[v.resPrime], AtLargeDepth A e g q t pos cut C := by
  obtain ⟨cut,hpos,hprev⟩ := finite_conclusion A g q t pos h ht
  obtain ⟨C,hC,hcan⟩ := common_bound A g q t pos h ht
  refine ⟨cut,C,hpos,hC,?_⟩
  intro e H L d hf κ Z I hκ r X hx D ha b U hu s hs P hP n v' P₀ hn hv' hp₀ hd hv hdiv
    c he hcop hbig ε l flag w k hw htop c' hfct hunit hflag hy M F weights hH hnw hlew hm hlists
  have hgt := above_t ht hC hH
  have old := hprev e H hgt.le (ht.trans_lt hgt) L d hf Z I hκ X hx D ha b U hu s hs P hd hv hdiv
    c he hcop hbig l flag w k hw htop c' hfct hunit hflag hy M F weights hnw
    (fun j => (hlew j).trans hgt.le) hm hlists
  exact ⟨old.1,old.2.1,old.2.2.trans (congrArg (BProbe.scale Z.U I)
    (hcan e P (NeZero.pos P) H hH X D hx ha F weights hnw hlew old.2.1))⟩

end
end Erdos366.Fibres
