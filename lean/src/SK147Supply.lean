import SK147Flags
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

variable (J : Places d a → TupleProbe d p v a Z m)

def rowParts : PairProbes d p v a Z m :=
  ⟨J,mixedFlags d b t U p v a Z m⟩

/-- The only remaining supply comparison on a tuple. -/
def jetInput : Prop :=
  ∀ q, ((J q).read (fun _ => xTuple d a m q) : ProductRead d p v a Z) ≤
    mixedReading d b t U p v a l Z

/-- A sufficient first-factor comparison, as used by the paper. -/
def jetsOnFirst : Prop :=
  ∀ q, ((J q).read (fun _ => tupleValue d m (first d a) q.1 q.2) :
    Read Z.series (fun _ => (first d a).env)) ≤
    (base (first d a) b.pr l).read Z

theorem fromFirst (hj : jetsOnFirst d b p v a l Z m J) :
    jetInput d b t U p v a l Z m J := by
  intro q
  refine Read.le_iff.mpr fun W u hu => ?_
  have hx := (mixedFacts d b t U p v a l Z hu).1.mono (hj q)
  exact (World.sees_read (.of_forall fun _ => xTyped d a m q)).mpr
    ⟨hu.assigns,((World.sees_read
      (.of_forall fun _ => tupleTyped d m (first d a) q.1 q.2)).mp hx).2⟩

theorem readingsAt [NeZero (modulus b.pr l)] (hd : modulus b.pr l ∣ m)
    (q : Places d a) {W : World Z.series} {u : W.Val (fun _ => PairSpace d a)}
    (hu : W.Sees (mixedReading d b t U p v a l Z) u) :
    W.Has (ceilingPort d p v a Z m hd q) (fun i w => xTuple d a m q (u i w)) ∧
    W.Has (ceilingPort d p v a Z m hd q ⊔ mixedFlags d b t U p v a Z m q)
      (fun i w => sumTuple d a m q (u i w)) := by
  have hs := mixedFacts d b t U p v a l Z hu
  have hx := primedSupply d l m (first d a) q.1 q.2 Z b.pr hd hs.1
  have hz := primedSupply d l m (spare d a) q.1 q.2 Z b.pr hd hs.2.1
  have hs' : W.Has (ceilingPort d p v a Z m hd q)
      (fun i w => sumTuple d a m q (u i w)) := hx.add hz
  exact ⟨hx,World.has_sup.mpr ⟨hs',flagSupply d b t U p v a l Z m hu q
    (World.has_pull.mp hs').1⟩⟩

theorem bothInputs (hp : p ∈ b.pr) (hd : modulus b.pr (l+k) ∣ m)
    (hj : jetInput d b t U p v a l Z m J) :
    twoInputs d b t U p v a l Z m
      (actualParts d b U p v a l k Z m hp hd (rowParts d b t U p v a Z m J)) := by
  let : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  intro q
  have hr := (dividesLater b.pr l k).trans hd
  constructor
  · refine Read.le_iff.mpr fun W u hu => ?_
    have ht := World.sees_read (W := W) (.of_forall fun _ => xTyped d a m q) (x := u)
      (P := J q)
    exact (World.sees_read (.of_forall fun _ => xTyped d a m q)).mpr
      ⟨hu.assigns,World.has_sup.mpr ⟨(readingsAt d b t U p v a l Z m hr q hu).1,
        (ht.mp (hu.mono (hj q))).2⟩⟩
  · refine Read.le_iff.mpr fun W u hu => ?_
    exact (World.sees_read (.of_forall fun _ => sumTyped d a m q)).mpr
      ⟨hu.assigns,(readingsAt d b t U p v a l Z m hr q hu).2⟩

end
end Erdos366.Skeleton.Neutral
