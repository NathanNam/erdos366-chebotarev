import SK182FlagAxes
import SK182Tiles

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



open Erdos366.BlockFlag Erdos366.HeadBlock
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]
variable (F : JetRange (G := G) d p v m) (j : Places d a)
local notation "dimX" => Fintype.card (Padded d)
local notation "dimY" => Fintype.card (Coord n S)
local notation "π₀" => layout dimX dimY

omit [NeZero m] in
/-- Each ordered jet acts on the original active packet, after quotient
reduction and the stage's simultaneous permutation of the alphabets. -/
theorem jetAt182 (r : TileIndex178 d) (z : Current d → ModO E m) :
    Prefix.read_coord (ModO E (v.val.resPrime.val^F.prec)) ((left π₀ ∘ tilePos182 d b) r)
      (Prefix.coord (Fin (dimX + dimY)) (Prefix.red E F.divides) (perm182 d b m z)) =
    Prefix.read_coord (ModO E (v.val.resPrime.val^F.prec)) (.inl (.inl r.1) : Current d)
      (Prefix.coord (Current d) (Prefix.red E F.divides) z) :=
  congrArg (Prefix.red E F.divides) (permAt182 d b m z (.inl (.inl r.1)))

/-- The M probe of the ordered clause, pulled back to the actual graph,
is supplied by fullJets at the same precision and root. -/
theorem jetPull182 (U : List (TileIndex178 d))
    (hf : 0 ≤ a.floor j.1) (hh : a.floor j.1 ≤ (G:ℝ)^250)
    (hG : (G:ℝ)^250 ≤ jetHeight d G) :
    let f := a.floor j.1
    let J := Prefix.joined Z a.out (Erdos366.SplitDigits.incl v.val)
      F.prec F.root f ((G:ℝ)^250 - f) U (left π₀ ∘ tilePos182 d b)
      (fun _ => tileFamily178 d v.val.resPrime) (fun _ => tileG182 d)
      (fun _ => tileQ182 d) (fun i => [i])
    let M := J.pull (up f) (fun _ => Prefix.coord (Fin (dimX + dimY))
      (Prefix.red E F.divides))
    M.pull (up f) (fun _ => perm182 d b m) ≤ fullJets d p v a Z m F j := by
  intro f J M
  unfold M J
  clear M J
  refine Probe.le_iff.mpr fun W z hz => ?_
  obtain ⟨hbase,hread⟩ := World.has_pull.mp
    (hz.mono (joinedTilesFull178 d p v a Z m F j U hf hh hG))
  have hperm := hbase.post_tap (fun _ => perm182 d b m)
  have hres := hperm.post_tap (fun _ =>
    Prefix.coord (Fin (dimX + dimY)) (Prefix.red E F.divides))
  refine World.has_pull.mpr ⟨hbase, World.has_pull.mpr ⟨hperm, ?_⟩⟩
  unfold Prefix.joined at hread ⊢
  induction U with
  | nil => exact hres
  | cons r U ih =>
    rw [List.foldr_cons] at hread ⊢
    obtain ⟨ht,hr⟩ := World.has_sup.mp hread
    refine World.has_sup.mpr ⟨ih ht, World.has_pull.mpr ⟨hres, ?_⟩⟩
    exact (World.has_pull.mp hr).2.congr (.of_forall fun i => funext fun w =>
      (jetAt182 d b p v m F r (z i w)).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.jetAt182
#print axioms Erdos366.Skeleton.Neutral.jetPull182
