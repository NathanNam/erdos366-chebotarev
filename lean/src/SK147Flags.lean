import SK147Prefix
import SK147Mixed
import SK147Rows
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

variable (R : Readings E (Current d) G) (α : Fin R.A) (z : Fin (batch G))
  (M : Matrix (TestIndex d) (Current d) (𝓞 E)) (j : TestIndex d)

omit [IsGalois ℚ E] [NeZero m] in
theorem tupleDot (w : R.Ω) :
    dotMod m (M j) (tupleValue d m R α z w) =
      modO m (signal R α z (M j) w) := by
  rw [signal_primed d M z j R α w]
  refine Eq.trans (congrArg (dotMod m (M j)) ?_)
    (dotMod_reduce m (M j) (fun c => primedValue d z R α c w))
  exact funext fun c => tupleComponent d m R α z w c

omit [IsGalois ℚ E] [NeZero m] in
theorem sumDot (q : Places d a) (w : PairSpace d a) :
    dotMod m (M j) (sumTuple d a m q w) =
      modO m (signal (first d a) q.1 q.2 (M j) w.1 +
        signal (spare d a) q.1 q.2 (M j) w.2) := by
  unfold sumTuple xTuple zTuple
  rw [map_add,map_add]
  exact congrArg₂ (· + ·) (tupleDot d m (first d a) q.1 q.2 M j w.1)
    (tupleDot d m (spare d a) q.1 q.2 M j w.2)

omit [IsGalois ℚ E] in
theorem primedSupply {v₀ : FinPlace E} {κ : ℝ}
    (Y : ScaledModel v₀ κ) {W : World Y.series} {u : W.Val (fun _ => R.Ω)}
    (pr : Finset Nat.Primes) [NeZero (modulus pr l)] (hd : modulus pr l ∣ m)
    (hu : W.Sees ((base R pr l).read Y) u) :
    W.Has (prefixPort (E := E) (Current d) Y.series R.out hd (R.floor α) ((G:ℝ)^250))
      (fun i w => tupleValue d m R α z (u i w)) := by
  have hs := prefixFromComponents Y R.out hd (R.floor α) ((G:ℝ)^250)
    (fun c i w => component R α z c (u i w)) (baseComponent R Y pr l hu α z)
  exact hs.congr (.of_forall fun i => funext fun w => funext fun c =>
    (tupleComponent d m R α z (u i w) c).symm)

def mixedFlags (q : Places d a) : TupleProbe d p v a Z m :=
  rowBlock m Z.series a.out (localBasis d b p v) (localDepth d b t U p v)
    (a.floor q.1) (testNonempty d)

theorem flagSupply {W : World Z.series} {u : W.Val (fun _ => PairSpace d a)}
    (hu : W.Sees (mixedReading d b t U p v a l Z) u)
    (q : Places d a) (hf : W.Has (Probe.tap (up (a.floor q.1)) : TupleProbe d p v a Z m)
      (fun i w => sumTuple d a m q (u i w))) :
    W.Has (mixedFlags d b t U p v a Z m q) (fun i w => sumTuple d a m q (u i w)) := by
  have hs := mixedFacts d b t U p v a l Z hu
  exact rowBlockSupply m Z.series a.out (localBasis d b p v) (localDepth d b t U p v)
    (a.floor q.1) (testNonempty d) hf _ (hs.2.2 q.1 q.2)
    (fun j i w => sumDot d a m (localBasis d b p v) j q (u i w))

end
end Erdos366.Skeleton.Neutral
