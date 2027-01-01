import SK148Cap
import SK148Project
import OAI.NumberTheory.Beal.ProbeCalculus.Push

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

variable (F : JetRange (G := G) d p v m) (r : LiveRun d) (q : Places d a)

def jetAt : TupleProbe d p v a Z m :=
  (rawJet d p v a Z m F r (a.floor q.1) ((G:ℝ)^250 - a.floor q.1)).pull
    (up (a.floor q.1)) (fun _ => coordinateMap d p v m F r)

omit [NeZero m] in
theorem clippedJet (hf : 0 ≤ a.floor q.1) (hg : (G:ℝ)^250 ≤ jetHeight d G) :
    rawJet d p v a Z m F r (a.floor q.1) ((G:ℝ)^250 - a.floor q.1) ≤
      rawJet d p v a Z m F r 0 (jetHeight d G) ⊔ Probe.tap (up (a.floor q.1)) := by
  have hj : runOrder d r + F.N - 1 ≤ F.prec :=
    (Nat.sub_le_sub_right (Nat.add_le_add_right (runBound d r) F.N) 1).trans F.padded
  have hq : 0 < runOrder d r := r.property.2
  have hn := F.many
  have ht : d.mesh.z r.val.2.2.1 * jetHeight d G ≤ Erdos366.Rho.top v.val.resPrime F.N F.prec F.root :=
    (mul_le_mul_of_nonneg_right (runRight d r) ((by positivity : (0:ℝ) ≤ G^250).trans hg)).trans F.enough
  exact capRise Z a.out a.pos (runLeft d r) hf (by positivity) hg r.val.1
    (by omega : 0 < F.prec) hn hj F.above ht

variable {W : World Z.series} {u : W.Val (fun _ => (first d a).Ω)}

theorem readJet (hc : markerClause d a)
    (hf : 0 ≤ a.floor q.1) (hg : (G:ℝ)^250 ≤ jetHeight d G)
    (hu : W.Sees ((base (first d a) b.pr l).read Z) u)
    (ht : W.Has (Probe.tap (up (a.floor q.1)) : TupleProbe d p v a Z m)
      (fun i w => tupleValue d m (first d a) q.1 q.2 (u i w))) :
    W.Has (jetAt d p v a Z m F r q) (fun i w => tupleValue d m (first d a) q.1 q.2 (u i w)) := by
  have hs := hu.mono (singleSupply d b p v a l Z m F r q hc)
  have hr := (World.sees_read (P := rawJet d p v a Z m F r 0 (jetHeight d G))
      (.of_forall fun _ => (primedSignal d a r q).typed.post
        (modO (v.val.resPrime.val^F.prec)))).mp hs
  refine World.has_pull.mpr ⟨ht, World.Has.mono ?_ (clippedJet d p v a Z m F r q hf hg)⟩
  exact World.has_sup.mpr ⟨hr.2.congr (.of_forall fun i => funext fun w =>
    (coordinateEq d p v a m F r q (u i w)).symm),ht.post_tap (fun _ => coordinateMap d p v m F r)⟩

end
end Erdos366.Skeleton.Neutral
