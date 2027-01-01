import SK142Data
import SK142Reduced
import SK142Fee

/-! Spectral 12541–12595, 13177–13200 and 13284–13322.
The only place sets used are entire fibres of rational primes. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Integral block diagonal flag with the source row order supplied
by Stage.readAt. The scalar flags are the identity. -/
def flag (p : Nat.Primes) (v : PPlace E p.val) :
    Matrix (Coord n S) (Coord n S) (𝓞 E) :=
  let f := (b.family p v).f
  Matrix.of fun i j => match i, j with
    | .inl k, .inl l => SymStep.entry n k.val l.val (f.i : 𝓞 E) f.j f.k f.l
    | .inr k, .inr l => if k = l then 1 else 0
    | _, _ => 0

def localBasis (p : Nat.Primes) (v : PPlace E p.val) :
    Matrix (TestIndex d) (Current d) (𝓞 E) :=
  Matrix.of fun i => match b.readAt i with
    | .inl k => pureBasis d b.rows (.inl k)
    | .inr k => Sum.elim (fun _ => 0) (flag d b p v k)

def localDepth (p : Nat.Primes) (v : PPlace E p.val) (i : TestIndex d) : ℝ :=
  Sum.elim (fun _ => U) (fun j => t (block j) + w d b p v j) (b.readAt i)

variable (a : Plan d G) (l : ℕ)

def plain : WindowPrice.Test E (first d a).env :=
  zeroTest d b.rows (tCoord t) a b.pr U l

def lower : WindowPrice.Test E (first d a).env :=
  zeroTest d b.rows (fun i => t (block i) - ShortRows.delta d (block i)) a b.pr U l

def changed (p : Nat.Primes) (v : PPlace E p.val) : WindowPrice.Test E (first d a).env :=
  base (first d a) b.pr l +
    extension (first d a) (localBasis d b p v) (localDepth d b t U p v)

/-- Zero-scale minus warm cost on X. At unweighted places this
still uses the local flag. Equality with the identity test needs proof. -/
def saving (sys : WindowPrice.System E) (p : Nat.Primes) (v : PPlace E p.val) : ℝ :=
  Calibration.net (first d a) sys.C (plain d b t U a l) -
  Calibration.net (first d a) (sys.W v.val a.κ₀) (changed d b t U a l p v)

def allowance (sys : WindowPrice.System E) : ℝ :=
  Calibration.net (first d a) sys.C (lower d b t U a l) -
  Calibration.net (first d a) sys.C (plain d b t U a l) + archFee d a

/-- Nominal bands, with the common leaf share cancelled. The lower
endpoint of pI may not exceed the upper endpoint of J/κ₀. -/
def meets (κ : ℝ) (I J : Band) : Finset Nat.Primes :=
  (Finset.range (⌊J.hi / (κ * I.lo)⌋₊ + 1)).biUnion fun m =>
    if hp : Nat.Prime m then
      if κ * m * I.lo ≤ J.hi ∧ J.lo ≤ κ * m * I.hi then {⟨m,hp⟩} else ∅
    else ∅

def large : Finset Nat.Primes :=
  Finset.univ.biUnion fun α : Fin a.A =>
    (a.old α).biUnion fun z =>
      Finset.univ.biUnion fun i : ↥d.positiveMass =>
        (a.current i).biUnion fun r =>
          if z.1 = r.1 then meets a.κ₀ r.2.2 z.2.2 else ∅

def total (sys : WindowPrice.System E) : ℝ :=
  ∑ p ∈ b.pr ∪ large d a, ∑ v : PPlace E p.val,
    v.place.weight * saving d b t U a l sys p v

def ready : Prop :=
  (G:ℝ)^250 < (G:ℝ)^300 / jetLoss d ∧
  (∀ α, a.floor α + U < (G:ℝ)^250) ∧ currentSeparated d a

/-- 8.8 in the one place-set instance needed after summation. -/
def neutralAt (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G) : Prop :=
  ∀ᶠ G : ℕ in atTop, ready d U (q G) →
    ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      total d b t U (q G) l sys ≤ allowance d b t U (q G) l sys

end
end Erdos366.Skeleton.Neutral
