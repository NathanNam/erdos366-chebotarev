import SK146End
import OAI.NumberTheory.Beal.Profile.Laws
import OAI.NumberTheory.Beal.JetBounds.Descent

/-! Propositions only. All measurements here use public probes on the
actual two-level laboratory index. No profile or descent laws are assumed. -/
namespace Erdos366.Register.Supply
noncomputable section
open scoped Classical
open NumberField Filter MeasureTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Profile
attribute [local instance] Cone.costs
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

/-- Prices 10.3, one ring input and profiles constant in the angular variable
on each given sector. Keep the order of the two arguments of defect. -/
def p10_3 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : FinPlace E) (κ : ℝ) (Z : ScaledModel v κ),
  ∀ (I : Sector) (a : ℝ) (f : ℝ → ℝ), Window a f →
  let F := Z.win I .id a f
  Probe.tap (up a) ≤ F ∧
  F.cap (up a) = Asymptotic.const Z.U (I.mass * ∫ r, f r - a ∂logHaar) ∧
  (∀ g : ℝ → ℝ, Window a g →
    let H := Z.win I .id a g
    H.defect F = Asymptotic.const Z.U (I.mass * ∫ r, max (g r - f r) 0 ∂logHaar) ∧
    F ⊔ H = Z.win I .id a (fun r => max (f r) (g r)) ∧
    F ⊓ H = Z.win I .id a (fun r => min (f r) (g r))) ∧
  (∀ J : Sector, J ≤ I → F.res J = Z.win J .id a f) ∧
  (∀ t : ℝ, F.shift (up t) = Z.win I .id (a+t) (fun r => f r + t)) ∧
  (∀ h : ℝ, a ≤ h →
    F ⊔ Probe.tap (up h) = Z.win I .id h (fun r => max h (f r)) ∧
    ((∀ r, 0 < r → f r ≤ h) → F ≤ Probe.tap (up h))) ∧
  (∀ (c : ∀ j, Z.R j) (d : ℝ), Z.Val c d →
    F.pull (up a) (fun j => Shape.id.scale (c j)) =
      Z.win I .id a (fun r => max a (f r - d / r))) ∧
  (∀ (J : Sector) (g h : ℝ → ℝ) (c : Cut), Window a g → Window a h →
    I ≤ c.I → J ≤ c.I → EnergyLe I J c.J f g h →
    ∀ (W : World Z.series) (x y : W.Val Z.R),
      W.Has F x → W.Has (Z.win J .id a g) y →
      W.Has (Z.view c .id a h) (fun j w => x j w * y j w)) ∧
  (0 < κ → (∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val) →
    ∀ (q : ℕ), (∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n) →
    ∀ (W : World Z.series) (x : W.Val Z.R),
      W.Has (Z.win I .id a (fun r => f (q * r))) x →
      W.Has F (fun j w => x j w ^ q))

/-- Prices 10.6, one radial representative per orbit. Read.cost takes a
zero-tapped atom as input, so the fresh increment specifies a ≥ 0. -/
def p10_6 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : FinPlace E) (κ : ℝ) (Z : ScaledModel v κ),
  ∀ (I : Sector) (q : ℕ), (∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n) →
  ∀ (s : Set ℝ), IsBand s → (∀ᵐ r ∂logHaar, ∃! n : ℤ, (q : ℝ) ^ n * r ∈ s) →
  ∀ (F : Type) [Finite F] [Nonempty F], Nat.card F = q →
  ∀ (l : Z.I → F → Z.B),
    (∀ᶠ i in Z.u, (∀ x, l i x ∈ (Z.lab i).O) ∧
      (∀ x, (Z.lab i).av (l i x ^ q - l i x) < 1) ∧
      (∀ x y, x ≠ y → (Z.lab i).av (l i x - l i y) = 1)) →
  ∀ a : ℝ,
  (∀ h : ℝ, a ≤ h → ∀ (W : World Z.series) (x : W.Val (fun _ => F)), W.Typed I x →
    (W.Has (Z.win I .id a (rise a h s)) (fun j w => Z.red j (l j.1 (x j w))) ↔
      W.At (up h) x)) ∧
  (0 ≤ a → ∀ f : ℝ → ℝ, Window a f → (∀ r, 0 < r → r ∉ s → f r = a) →
    let B : Read Z.series (fun _ => Env.atom I F) := Read.tap (up a) (fun _ => id)
    let R : Read Z.series (fun _ => Env.atom I F) :=
      (Z.win I .id a f).read (fun j x => Z.red j (l j.1 x))
    (B ⊔ R).cost - B.cost =
      Asymptotic.const Z.U (I.mass * ∫ r, f r - a ∂logHaar))

/-- Prices 10.8, the actual laboratory series, arbitrary finite additive quotients. -/
def p10_8 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : FinPlace E) (κ : ℝ) (Z : ScaledModel v κ),
  ∀ (X Y : Z.ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    (α : ∀ i, X i →+ Y i), (∀ᶠ i in Z.U, Function.Surjective (α i)) →
  ∀ (I : Sector) (a : ℝ),
  (∀ F G : Probe Z.series I Y, Probe.tap (up a) ≤ F → Probe.tap (up a) ≤ G →
    (F.pull (up a) α).cap (up a) = F.cap (up a) ∧
    (F.pull (up a) α).defect (G.pull (up a) α) = F.defect G ∧
    (F.pull (up a) α ≤ G.pull (up a) α ↔ F ≤ G)) ∧
  ∀ (h : ℝ), a ≤ h → ∀ P : Probe Z.series I X, Probe.tap (up a) ≤ P →
    P ≤ Probe.tap (up h) →
    ((∃! F : Probe Z.series I Y,
      Probe.tap (up a) ≤ F ∧ F ≤ Probe.tap (up h) ∧ F.pull (up a) α = P) ↔
      ∀ (W : World Z.series) (x : W.Val X), W.Has (Probe.tap (up a) : Probe Z.series I X) x →
        (∀ i w, α i (x i w) = 0) → W.Has P x)

/-- Prices 10.10. Present the quotient by its surjection and exact kernel.
For L = 1 a chosen residue embedding and compatible lifts are inputs. -/
def p10_10 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : FinPlace E) (κ : ℝ) (Z : ScaledModel v κ),
  0 < κ → ∀ (L : ℕ), 0 < L → ∀ (a : ℝ) (f : ℝ → ℝ), Window a f →
  (∀ r, 0 < r → r * (f r - a) ≤ L * κ * Real.log v.resPrime.val) →
  ∀ (Y : Z.ι → Type) [∀ j, Finite (Y j)] [∀ j, CommRing (Y j)]
    (π : ∀ j, Z.R j →+* Y j),
    (∀ᶠ j in Z.U, Function.Surjective (π j) ∧
      ∀ z, π j z = 0 ↔ ∃ w : Z.R j, z = (v.resPrime.val : Z.R j) ^ L * w) →
  ∃ D : ∀ I : Sector, Probe Z.series I Y, ∀ I : Sector,
    Probe.tap (up a) ≤ D I ∧ (D I).pull (up a) (fun j => (π j).toAddMonoidHom) = Z.win I .id a f ∧
    (∀ J : Sector, J ≤ I → (D I).res J = D J) ∧
    (∀ h : ℝ, a ≤ h → (∀ r, 0 < r → f r ≤ h) → D I ≤ Probe.tap (up h)) ∧
    (L = 1 → ∀ (F : Type) [Field F] [Finite F] [CharP F v.resPrime.val] (ι : ∀ j, F →+ Y j),
      (∀ᶠ j in Z.U, ∃ ρ : F →+* Y j, Function.Injective ρ ∧ ι j = ρ.toAddMonoidHom) →
      ∀ (W : World Z.series) (x : W.Val (fun _ => F)) (y : W.Val Z.R),
      W.Has (Probe.tap (up a) : Probe Z.series I (fun _ => F)) x →
      W.Has (Probe.tap (up a) : Probe Z.series I Z.R) y →
      (∀ᶠ j in Z.U, ∀ w, π j (y j w) = ι j (x j w)) →
      (W.Has ((D I).pull (up a) ι) x ↔ W.Has (Z.win I .id a f) y))

end
end Erdos366.Register.Supply
