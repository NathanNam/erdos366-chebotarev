import SK146Evaluate
import OAI.NumberTheory.Beal.Profile.Raster
import OAI.NumberTheory.Beal.Profile.Energy

/-! Prices 9.3, 9.4, 9.5 and 9.7 before rescaling. Open statements
in the local model, with actual context extensions and attachments. -/
namespace Erdos366.Register.Supply
noncomputable section
open scoped Classical
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.ProbeCalculus
attribute [local instance] Cone.costs
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8200

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
  {C : LocalModel.ι B → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]

/-- The actual public probe represented in the raw attachment calculus. -/
def monRaw {I : Sector} (F : Probe L.series I L.R) : Internal.Raw L.series L.R :=
  (show Internal.Probe L.series I L.R from F).rep

def monSupply (Γ : Internal.Ctx L.series C) (I : Sector) (a : ℝ)
    (f : ℝ → ℝ) (x : ∀ i, C i → L.R i) : Prop :=
  Γ.Typed I x ∧ Γ.Supplies (monRaw L (L.raster I .id a f)) x

/-- Radial on J and extended by the common floor elsewhere. Only sums
of positive total radius pointing into J need a test. An individual
part can carry zero radius. -/
def monTest {n : ℕ} (m : Fin n → ℕ) (I : Fin n → Sector) (J : Sector)
    (f : Fin n → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (t : Fin n → ℕ) (d : ∀ j, Fin (t j) → ℕ),
    (∀ j k, 0 < d j k) → (∀ j, ∑ k, d j k = m j) →
    ∀ (r : ∀ j, Fin (t j) → ℝ), (∀ j k, 0 ≤ r j k) →
    ∀ (u : ∀ j, Fin (t j) → ℝ), (∀ j k, u j k ∈ I j) →
    let b : ℕ := ∏ j, ((m j).factorial / ∏ k, (d j k).factorial)
    let R : ℝ := ∑ j, ∑ k, (d j k : ℝ) * r j k
    0 < R → (∑ j, ∑ k, (d j k : ℝ) * r j k * u j k) / R ∈ J →
    R * g R ≤ -Real.log (L.av (b : B)) + ∑ j, ∑ k, (d j k : ℝ) * (r j k * f j (r j k))

/-- Prices 6765–6785. Retain the arities and exponents used by the next
two corollaries. All positive multiplicity splittings must pass. -/
def p9_3 : Prop :=
  ∀ (B : Type) [Field B] [CharZero B] (p : Nat.Primes) (L : LocalModel B p)
    (C : LocalModel.ι B → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (Γ : Internal.Ctx L.series C) (n : ℕ) (m : Fin n → ℕ),
  ((n = 2 ∧ ∀ j, m j = 1) ∨ (n = 1 ∧ ∃ v : ℕ, 0 < v ∧ ∀ j, m j = p.val ^ v)) →
  ∀ (A : Sector) (I : Fin n → Sector), (∀ j, I j ≤ A) →
  ∀ (a : ℝ) (f : Fin n → ℝ → ℝ) (g : ℝ → ℝ), (∀ j, Radial a (f j)) → Radial a g →
    ∀ (x : Fin n → ∀ i, C i → L.R i), (∀ j, monSupply L Γ (I j) a (f j) (x j)) →
    let y := fun i z => ∏ j, (x j i z) ^ m j
    (monTest L m I A f g → monSupply L Γ A a g y) ∧
    (n = 2 → ∀ J : Sector, J ≤ A → monTest L m I J f g →
      Γ.Typed A y ∧ Γ.Supplies (monRaw L ((L.raster J .id a g).focus A (up a))) y)

/-- Prices 6790–6803 for two inputs. Quantify over realized values
in every context, including every context realizing the gate. -/
def p9_4 : Prop :=
  ∀ (B : Type) [Field B] [CharZero B] (p : Nat.Primes) (L : LocalModel B p)
    (C : LocalModel.ι B → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (Γ : Internal.Ctx L.series C) (I K A : Sector), I ≤ A → K ≤ A →
  ∀ (a : ℝ) (f g h : ℝ → ℝ), Radial a f → Radial a g → Radial a h →
  ∀ (x y : ∀ i, C i → L.R i), monSupply L Γ I a f x → monSupply L Γ K a g y →
    let z := fun i u => x i u * y i u
    (EnergyLe I K A f g h → monSupply L Γ A a h z) ∧
    ∀ J : Sector, between I K J A → EnergyLe I K J f g h →
      ∀ out : ∀ i, C i → L.R i, isFragment Γ A J z out → monSupply L Γ J a h out

/-- Prices 6834–6843. The coefficient is the actual local valuation
of p, before multiplying by the outer rescaling index. -/
def p9_5 : Prop :=
  ∀ (B : Type) [Field B] [CharZero B] (p : Nat.Primes) (L : LocalModel B p)
    (C : LocalModel.ι B → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (Γ : Internal.Ctx L.series C) (I : Sector) (a : ℝ) (g : ℝ → ℝ), Radial a g →
  (∀ r, 0 < r → r * (g r - a) ≤ -Real.log (L.av (p.val : B))) →
  ∀ q : ℕ, (∃ v : ℕ, 0 < v ∧ q = p.val ^ v) → ∀ x : ∀ i, C i → L.R i,
    monSupply L Γ I a (fun r => g (q * r)) x →
    monSupply L Γ I a g (fun i z => (x i z) ^ q)

/-- Prices 6929–6946. A cell label is a function of radius and slope.
The entire zero neighborhood has label 0. Sites need not be vertical. -/
def p9_7 : Prop :=
  ∀ (B : Type) [Field B] [CharZero B] (p : Nat.Primes) (L : LocalModel B p)
    (C : LocalModel.ι B → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (Γ : Internal.Ctx L.series C) (I : Sector) (a : ℝ) (f : ℝ → ℝ), Radial a f →
  ∀ x : ∀ i, C i → L.R i, monSupply L Γ I a f x →
  ∀ (t : ℕ) (cell : ℝ → ℝ → Fin (t+1)),
    (∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 ≤ r → r < ε → ∀ u ∈ I, cell r u = 0) →
  ∀ D : Fin (t+1) → Finset (Plane × ℝ),
    (∀ r : ℝ, 0 ≤ r → ∀ u ∈ I, ∀ d ∈ D (cell r u),
       r * temp u d.1 - d.2 < r * f r) →
  ∀ᶠ b : ℝ in atBot, b ≤ a ∧
    ∃ P : Internal.Raw L.series L.R, Γ.Supplies P x ∧
    ∃ (c : Fin (t+1) → B) (w : Fin (t+1) → ∀ i, C i × P.Y i → L.R i),
      (∀ i z, x i z.1 = ∑ j, L.red i (c j) * w j i z) ∧
      ∀ j, c j ∈ L.O ∧ c j ≠ 0 ∧
        let Δ := Γ.att P x
        let k := -Real.log (L.av (c j))
        Δ.Typed I (w j) ∧ Δ.At (fun _ => up b) (w j) ∧
        ∀ d ∈ D j, 0 < d.2 + k ∧
          Δ.Supplies (monRaw L (L.query I .id (up b) d.1 (d.2 + k))) (w j)

end
end Erdos366.Register.Supply
