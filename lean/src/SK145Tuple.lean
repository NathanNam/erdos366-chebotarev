import SK144End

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

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

/-- Locations in the list are packet and batch pairs, without a
separate copy for each coordinate of a single tuple. -/
abbrev Places := Fin a.A × Fin (batch G)

abbrev TupleProbe := Probe Z.series a.out (fun _ => Current d → ModO E m)

def tupleValue (r : Readings E (Current d) G) (i : Fin r.A) (j : Fin (batch G))
    (w : r.Ω) : Current d → ModO E m :=
  fun c => modO m ((literal r i j (fun t => if c = t then 1 else 0)).x w)

omit [IsGalois ℚ E] [NeZero m] in
theorem tupleTyped (r : Readings E (Current d) G) (i : Fin r.A) (j : Fin (batch G)) :
    r.env.Typed r.out (tupleValue d m r i j) := by
  intro w z hw
  funext c
  exact congrArg (modO m) ((literal r i j (fun t => if c = t then 1 else 0)).typed hw)

abbrev productEnv := (first d a).env.prod (spare d a).env
abbrev ProductRead := Read Z.series (fun _ => productEnv d a)
abbrev SpareRead := Read Z.series (fun _ => (spare d a).env)

def xTuple (j : Places d a) (w : (first d a).Ω × (spare d a).Ω) :=
  tupleValue d m (first d a) j.1 j.2 w.1

def zTuple (j : Places d a) := tupleValue d m (spare d a) j.1 j.2

def sumTuple (j : Places d a) (w : (first d a).Ω × (spare d a).Ω) :=
  xTuple d a m j w + zTuple d a m j w.2

omit [IsGalois ℚ E] [NeZero m] in
theorem xTyped (j : Places d a) :
    (productEnv d a).Typed a.out (xTuple d a m j) :=
  fun _ _ h => tupleTyped d m (first d a) j.1 j.2 h.1

omit [IsGalois ℚ E] [NeZero m] in
theorem zTyped (j : Places d a) : (spare d a).env.Typed a.out (zTuple d a m j) :=
  tupleTyped d m (spare d a) j.1 j.2

omit [IsGalois ℚ E] [NeZero m] in
theorem sumTyped (j : Places d a) :
    (productEnv d a).Typed a.out (sumTuple d a m j) :=
  fun _ _ h => congrArg₂ (· + ·) (xTyped d a m j h) (zTyped d a m j h.2)

def mixedReading : ProductRead d p v a Z :=
  (WindowPrice.Test.read Z (mixedTest d a b.pr l (localBasis d b p v)
    (localDepth d b t U p v))).comap (fun _ => ⇑(iso d a))

def baseReading : SpareRead d p v a Z :=
  (base (spare d a) b.pr l).read Z

def fullReading : SpareRead d p v a Z :=
  (reserveTop d l k (spare d a) b.pr).read Z

def zRead (j : Places d a) (P₀ : TupleProbe d p v a Z m) : SpareRead d p v a Z :=
  P₀.read (fun _ => zTuple d a m j)

def batchRead (P₀ : Places d a → TupleProbe d p v a Z m) : SpareRead d p v a Z :=
  Finset.univ.sup fun j => zRead d p v a Z m j (P₀ j)

def withBase (P₀ : Places d a → TupleProbe d p v a Z m) : SpareRead d p v a Z :=
  baseReading d b p v a l Z ⊔ batchRead d p v a Z m P₀

end
end Erdos366.Skeleton.Neutral
