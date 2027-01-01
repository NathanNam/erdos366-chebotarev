import SK141Geometry

/-! Spectral 7.4(2),(5). Prefix and marker capacities, and the
positive-scale reserve test, on the very same packet product. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (p : Plan d G)
variable {C : Type} [Fintype C] (r : Readings E C G)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

def normalizer : ℝ := (r.A : ℝ) * batch G * r.out.mass

def priorCost (l : ℕ) : ℝ :=
  (sys.C.cost (r.background + r.markers + prefixes r pr l) -
    sys.C.cost r.background) / normalizer r

def capWindows (s : ℝ) (h : 0 < s) (U : Labels E L) : ℝ :=
  ∑ z ∈ U, logSize (expanded d z.1 z.2.2 s h G) * (p.tag z.1).mass * (G:ℝ)^300

def capacity (j : C → Alphabet d) (l : ℕ) : ℝ :=
  ((∑ a : Fin p.A, ∑ c : C,
    (capWindows d p p.κ₀ p.pos (now d p (j c)) + capWindows d p 1 one_pos (p.old a) +
      p.out.mass * Module.finrank ℚ E * Real.log (modulus pr l) * (G:ℝ)^250)) *
      batch G) / normalizer (restrictTo d p j)

def priorError (l : ℕ) (j : C → Alphabet d) : ℝ :=
  priorCost (restrictTo d p j) sys pr l - capacity d p pr j l

def observedBase (pr : Finset Nat.Primes) (price : WindowPrice.TestPrice E) (l : ℕ) : ℝ :=
  (price.cost (base r pr l) - price.cost r.background) / normalizer r

def deeper (l a₀ : ℕ) : WindowPrice.Test E r.env :=
  ∑ a, ∑ b, ∑ c : C, WindowPrice.Test.tap
    { literal r a b (fun j => if c = j then 1 else 0) with m := modulus pr (l+a₀) }
      ((G:ℝ)^250)

def reserveError (price : WindowPrice.TestPrice E) (l a₀ : ℕ) : ℝ :=
  let prior := base r pr l
  let gain := (price.cost (prior + deeper r pr l a₀) - price.cost prior) / normalizer r
  gain - Fintype.card C * (Module.finrank ℚ E : ℝ) *
    Real.log ((modulus pr (l+a₀) : ℝ) / modulus pr l) *
    ((∑ a, ((G:ℝ)^250 - r.floor a)) / r.A)

def priorReserve (q : ∀ G : ℕ, Plan d G) : Prop :=
  (∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
    |priorError d (q G) sys pr l (onX d)| ≤ tiny k G ∧
    |priorError d (q G) sys pr l (C := Padded d ⊕ Coord n S)
      (fun z => Sum.inr (Sum.inr z))| ≤ tiny k G ∧
    ∀ b ∈ pr, ∀ v : PPlace E b.val,
      let Z := spare d (q G)
      |observedBase Z pr (sys.W v.val (q G).κ₀) l - observedBase Z pr sys.C l| ≤ tiny k G) ∧
  ∀ a₀ : ℕ, 0 < a₀ → ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
    ∀ b ∈ pr, ∀ v : PPlace E b.val,
      |prefixMean G (fun l => reserveError (spare d (q G)) pr (sys.W v.val (q G).κ₀) l a₀)| ≤ ε

end
end Erdos366.Skeleton.Calibration
