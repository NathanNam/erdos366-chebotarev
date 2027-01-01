import SK148Read
import SK148Range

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

variable (F : JetRange (G := G) d p v m) (q : Places d a)

/-- All runs use the same precision and root. The empty reading still
retains the tuple at the floor. -/
def joinRuns (R : List (LiveRun d)) : TupleProbe d p v a Z m :=
  R.foldr (fun r J => jetAt d p v a Z m F r q ⊔ J) (Probe.tap (up (a.floor q.1)))

def fullJets : TupleProbe d p v a Z m := joinRuns d p v a Z m F q (everyRun d)

theorem hasRuns {W : World Z.series} {u : W.Val (fun _ => Current d → ModO E m)}
    (R : List (LiveRun d)) :
    W.Has (joinRuns d p v a Z m F q R) u ↔
    W.Has (Probe.tap (up (a.floor q.1)) : TupleProbe d p v a Z m) u ∧
      ∀ r ∈ R, W.Has (jetAt d p v a Z m F r q) u := by
  unfold joinRuns
  induction R with
  | nil => simp
  | cons r R ih =>
    rw [List.foldr_cons,World.has_sup,ih,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem hasFullJets {W : World Z.series} {u : W.Val (fun _ => Current d → ModO E m)} :
    W.Has (fullJets d p v a Z m F q) u ↔
    W.Has (Probe.tap (up (a.floor q.1)) : TupleProbe d p v a Z m) u ∧
      ∀ r, W.Has (jetAt d p v a Z m F r q) u := by
  rw [fullJets,hasRuns]
  exact ⟨fun h => ⟨h.1,fun r => h.2 r (listed d r)⟩,fun h => ⟨h.1,fun r _ => h.2 r⟩⟩

theorem fullSupply (hc : markerClause d a)
    (hf : ∀ i, 0 ≤ a.floor i) (hg : (G:ℝ)^250 ≤ jetHeight d G)
    (hd : modulus b.pr l ∣ m) :
    jetsOnFirst d b p v a l Z m (fullJets d p v a Z m F) := by
  let : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  intro j
  refine Read.le_iff.mpr fun W u hu => ?_
  have ht := (World.has_pull.mp
    (primedSupply d l m (first d a) j.1 j.2 Z b.pr hd hu)).1
  exact (World.sees_read (.of_forall fun _ => tupleTyped d m (first d a) j.1 j.2)).mpr
    ⟨hu.assigns,(hasFullJets d p v a Z m F j).mpr ⟨ht,
      fun r => readJet d b p v a l Z m F r j hc (hf j.1) hg hu ht⟩⟩

end
end Erdos366.Skeleton.Neutral
