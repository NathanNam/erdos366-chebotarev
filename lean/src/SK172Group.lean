import SK172Bands

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open OAI.NumberTheory.Beal.WindowPrice
open Global366.RealLocal

omit [IsGalois ℚ E] in
/-- Grouping by the actual leaf index works for tests and for charges. -/
theorem groupLeaf {R : Type} [AddCommMonoid R] (A : Labels E L)
    (f : L → (Gal(E/ℚ) × Band) → R) :
    (∑ z ∈ A, f z.1 z.2) = ∑ l : L, ∑ j : leafSites A l, f l j.val.2 := by
  calc
    _ = ∑ l : L, ∑ z ∈ A.filter (fun z => z.1 = l), f z.1 z.2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun t => f t j.val.2) (Finset.mem_filter.mp j.property).2

/-- A leaf of a fixed packet, restricted to its current marker list.
No coordinate of the packet other than this leaf is read here. -/
def oneLeaf (α : Fin a.A) (i : ↥d.positiveMass) (b : Fin (batch G)) (l : L) (T : ℝ) :=
  let t := a.pkt α (.inl (.inl i))
  ∑ j : leafSites (a.current i) l,
    let f := RingOfIntegers.mapRingHom j.val.2.1.toRingHom
    Test.win (Win.marker (a.tag l) (fun w => f (t.leaf l b w))
      (fun _ _ he => congrArg f (t.ht l b he))) (expanded d l j.val.2.2 a.κ₀ a.pos G) T

variable (α : Fin a.A) (i : ↥d.positiveMass) (T : ℝ)

omit [IsGalois ℚ E] in
theorem splitByLeaf :
    windows d a α (.inl (.inl i)) T a.κ₀ a.pos (a.current i) =
      ∑ b : Fin (batch G), ∑ l : L, oneLeaf d a α i b l T := by
  unfold windows
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  let t := a.pkt α (.inl (.inl i))
  exact groupLeaf (a.current i) (fun l z =>
    let f := RingOfIntegers.mapRingHom z.1.toRingHom
    Test.win (Win.marker (a.tag l) (fun w => f (t.leaf l b w))
      (fun _ _ he => congrArg f (t.ht l b he))) (expanded d l z.2 a.κ₀ a.pos G) T)

theorem sumLeafCost
    (h : ∀ (b : Fin (batch G)) (l : L), ((oneLeaf d a α i b l T).read Z).UB ⊥
      (Asymptotic.const Z.U ((∑ j : leafSites (a.current i) l,
        logSize (expanded d l j.val.2.2 a.κ₀ a.pos G) * (a.tag l).mass * T) -
        (a.tag l).mass * (fullContactAt (d.mesh.z 0) d.mesh.M v
           (SlotEnergy.indicator d.marked i.val l) / share d l)))) :
    ((windows d a α (.inl (.inl i)) T a.κ₀ a.pos (a.current i)).read Z).UB ⊥
      (Asymptotic.const Z.U (∑ _j : Fin (batch G),
        ((∑ z ∈ a.current i, logSize (expanded d z.1 z.2.2 a.κ₀ a.pos G) *
          (a.tag z.1).mass * T) - ∑ l : L, (a.tag l).mass *
            (fullContactAt (d.mesh.z 0) d.mesh.M v
              (SlotEnergy.indicator d.marked i.val l) / share d l)))) := by
  rw [splitByLeaf,groupLeaf (a.current i) (fun l z =>
    logSize (expanded d l z.2 a.κ₀ a.pos G) * (a.tag l).mass * T)]
  simp only [← Finset.sum_sub_distrib, Test.read_sum, map_sum]
  exact chargeSum Z (fun b => chargeSum Z (h b))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.groupLeaf
#print axioms Erdos366.Skeleton.Neutral.oneLeaf
#print axioms Erdos366.Skeleton.Neutral.splitByLeaf
#print axioms Erdos366.Skeleton.Neutral.sumLeafCost
