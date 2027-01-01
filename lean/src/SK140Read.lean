import SK139DepthUse
import CV11Mean
import LeafScale

/-! Common one-copy observations for Spectral 7.21. These data describe
the measurement after packet construction, not a criterion for being a packet. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone
open Erdos366.Skeleton.Depths Erdos366.LeafScale
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7200

variable {E : Type} [Field E] [NumberField E] {G : ℕ} {C : Type} [Fintype C]

/-- Finite assignments after taking the product. The ambient sector,
priming and all observations are the same across prefix levels. -/
structure Readings (E C : Type) [Field E] [NumberField E] [Fintype C] (G : ℕ) where
  A : ℕ
  many : 0 < A
  Ω : Type
  [assignments : Fintype Ω]
  [existsAssignment : Nonempty Ω]
  env : Env Ω
  out : Sector
  value : Fin A → Fin (batch G) → C → Ω → 𝓞 E
  typed : ∀ a b c, env.Typed out (value a b c)
  mix : Matrix (Fin A) (Fin A) (𝓞 E)
  unimodular : Function.Bijective mix.mulVec
  width : Fin A → ℝ
  floor : Fin A → ℝ
  background : WindowPrice.Test E env
  markers : WindowPrice.Test E env

attribute [instance] Readings.assignments Readings.existsAssignment

variable (r : Readings E C G)

def signal (a : Fin r.A) (b : Fin (batch G)) (m : C → 𝓞 E) (z : r.Ω) : 𝓞 E :=
  ∑ i, ∑ c, r.mix a i * (m c * r.value i b c z)

/-- An actual exact (modulus zero) observation. Typing follows from
the common output sector even after priming and changing rows. -/
def literal (a : Fin r.A) (b : Fin (batch G)) (m : C → 𝓞 E) : WindowPrice.Tap E r.env :=
  ⟨.full r.out, signal r a b m, by
    intro z z' he
    unfold signal
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
      congrArg (fun t => r.mix a i * (m c * t)) (r.typed i b c he), 0⟩

def modulus (pr : Finset Nat.Primes) (l : ℕ) : ℕ := (∏ p ∈ pr, p.val)^l

def prefixes (pr : Finset Nat.Primes) (l : ℕ) : WindowPrice.Test E r.env :=
  ∑ a, ∑ b, ∑ c, WindowPrice.Test.tap
    ⟨.full r.out, r.value a b c, r.typed a b c, modulus pr l⟩ ((G:ℝ)^250)

def ground : WindowPrice.Test E r.env :=
  ∑ a, ∑ b, ∑ c : C, WindowPrice.Test.tap
    (literal r a b (fun j => if c = j then 1 else 0)) (r.floor a)

def base (pr : Finset Nat.Primes) (l : ℕ) : WindowPrice.Test E r.env :=
  r.background + r.markers + prefixes r pr l + ground r

def extension {D : Type} [Fintype D] (M : Matrix D C (𝓞 E)) (h : D → ℝ) :
    WindowPrice.Test E r.env :=
  ∑ a, ∑ b, ∑ j, WindowPrice.Test.tap (literal r a b (M j)) (r.floor a + h j)

/-- Background subtraction cancels in this difference. -/
def increment {D : Type} [Fintype D] (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) (M : Matrix D C (𝓞 E)) (h : D → ℝ) : ℝ :=
  let prior := base r pr l
  (sys.C.cost (prior + extension r M h) - sys.C.cost prior) /
    ((r.A : ℝ) * batch G * r.out.mass)

def fee (pr : Finset Nat.Primes) (l : ℕ) : ℝ :=
  (Module.finrank ℚ E : ℝ) * ((∑ i, r.width i) / r.A - Real.log (modulus pr l))

def prefixMean (G : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ l : Fin (G^40), f (l.val + 1)) / ((G:ℝ)^40)

end
end Erdos366.Skeleton.Calibration
