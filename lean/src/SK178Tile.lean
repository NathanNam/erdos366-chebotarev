import SK175Selected
import SK171Pull
import SK148Join
import AC21Jets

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
variable (i : ↥d.positiveMass)

open OAI.NumberTheory.Beal.Profile Erdos366.Cells

omit [NeZero M] in
/-- Restriction to a half-open cell at any floor and any nonnegative depth. -/
theorem tileBelow178 (D H : ℝ) (hh : 0 ≤ H) (j : PriorTile d i) (r : LiveRun d)
    (hg : r.val.1 = tileAut d i j) (hq : runOrder d r = tileOrder d i j)
    (hs : (tileBands d i v.val.resPrime).active j ⊆ runBand d r)
    (htop : d.mesh.z r.val.2.2.1 * H ≤ Erdos366.Rho.top v.val.resPrime F.N F.prec F.root) :
    Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v.val) (tileAut d i j) D
      (tileOrder d i j) F.prec F.root
      (Erdos366.Cells.depth ((tileBands d i v.val.resPrime).active j) H) ≤
      rawJet d p v a Z M F r D H := by
  have hb := singleBand (runLeft d r) hh htop
  have hle : Erdos366.Cells.depth ((tileBands d i v.val.resPrime).active j) H ≤
      rise 0 H (runBand d r) := by
    intro z
    by_cases hz : z ∈ (tileBands d i v.val.resPrime).active j
    · rw [Erdos366.Cells.depth, Set.indicator_of_mem hz, rise_of_mem _ _ (hs hz)]
      exact le_max_right _ _
    · rw [Erdos366.Cells.depth, Set.indicator_of_notMem hz]
      unfold rise
      split
      · exact le_max_left _ _
      · exact le_rfl
  rw [← hg, ← hq]
  have hj : 1 ≤ runOrder d r := r.property.2
  refine Erdos366.Scalar.smaller Z a.out (Erdos366.SplitDigits.incl v.val)
    F.prec F.root D r.val.1 a.pos (hj.trans (runBound d r)) F.many (runBound d r)
    F.padded F.above (isBand_Icc (runLeft d r) _) hb ?_ hle
  refine ⟨depth_window ((tileBands d i v.val.resPrime).band j) hh,
    .of_forall fun z hz => Set.indicator_of_notMem (fun h => hz (hs h)) _, ?_⟩
  filter_upwards [hb.2.2] with z hz
  intro h
  exact (mul_le_mul_of_nonneg_left (hle z) ((runLeft d r).le.trans h.1)).trans (hz h)

/-- Read a half-open tile on the tuple's live coordinate after quotient reduction. -/
def tileJet178 (j : PriorTile d i) (D H : ℝ) : TupleProbe d p v a Z M :=
  (Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v.val) (tileAut d i j) D
    (tileOrder d i j) F.prec F.root
    (Erdos366.Cells.depth ((tileBands d i v.val.resPrime).active j) H)).pull
      (up D) (fun _ => (Jets.reduce F.divides).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun _ : Current d => ModO E M) (.inl (.inl i))))

theorem tileBelowPull178 (D H : ℝ) (hh : 0 ≤ H) (j : PriorTile d i) (r : LiveRun d)
    (hi : r.val.2.2.2 = i) (hg : r.val.1 = tileAut d i j) (hq : runOrder d r = tileOrder d i j)
    (hs : (tileBands d i v.val.resPrime).active j ⊆ runBand d r)
    (htop : d.mesh.z r.val.2.2.1 * H ≤ Erdos366.Rho.top v.val.resPrime F.N F.prec F.root) :
    tileJet178 d p v a Z M F i j D H ≤
      (rawJet d p v a Z M F r D H).pull (up D) (fun _ => coordinateMap d p v M F r) := by
  subst i
  exact Probe.pull_mono _ (tileBelow178 d p v a Z M F _ D H hh j r hg hq hs htop)

/-- At the actual tuple floor and prefix ceiling, the requested tile is
below a closed run in the same joined marker probe. -/
theorem tileFull178 (j : PriorTile d i) (q : Places d a)
    (hf : 0 ≤ a.floor q.1) (hh : a.floor q.1 ≤ (G:ℝ)^250)
    (hG : (G:ℝ)^250 ≤ jetHeight d G) :
    tileJet178 d p v a Z M F i j (a.floor q.1) ((G:ℝ)^250 - a.floor q.1) ≤
      fullJets d p v a Z M F q := by
  obtain ⟨r,hi,hg,hq,hs⟩ := tileRun d i v.val.resPrime j
  have he : (G:ℝ)^250 - a.floor q.1 ≤ jetHeight d G :=
    (sub_le_self _ hf).trans hG
  have hm : 0 < d.mesh.z d.mesh.N :=
    d.mesh.positive.trans_le (d.mesh.increasing.monotoneOn (Nat.zero_le _)
      (le_refl d.mesh.N) (Nat.zero_le _))
  have ht := (mul_le_mul (runRight d r) he (sub_nonneg.mpr hh) hm.le).trans F.enough
  refine (tileBelowPull178 d p v a Z M F i _ _ (sub_nonneg.mpr hh)
    j r hi hg hq hs ht).trans ?_
  refine Probe.le_iff.mpr fun W u hu => ?_
  exact ((hasFullJets d p v a Z M F q).mp hu).2 r

/-- Cells indexed simultaneously over all live packet coordinates. -/
abbrev TileIndex178 := Σ i : ↥d.positiveMass, PriorTile d i

def tileFamily178 (p' : Nat.Primes) : Erdos366.Cells.Family p' (TileIndex178 d) where
  active j := (tileBands d j.1 p').active j.2
  band j := (tileBands d j.1 p').band j.2

/-- The join used in the prefix formula, on every positive packet cell
visited by the traversal. The quotient is reduced before coordinate selection. -/
def joinedTiles178 (q : Places d a) (U : List (TileIndex178 d)) : TupleProbe d p v a Z M :=
  (Erdos366.Prefix.joined Z a.out (Erdos366.SplitDigits.incl v.val)
    F.prec F.root (a.floor q.1) ((G:ℝ)^250 - a.floor q.1) U
    (fun j => (.inl (.inl j.1) : Current d)) (fun _ => tileFamily178 d v.val.resPrime)
    (fun _ j => tileAut d j.1 j.2) (fun _ j => tileOrder d j.1 j.2) (fun j => [j])).pull
      (up (a.floor q.1)) (fun _ => Erdos366.Prefix.coord (Current d)
        (Erdos366.Prefix.red E F.divides))

/-- Any traversal, including the full finite list, is supplied on the
actual tuple at its own floor. Repeated visits require no extra conditions. -/
theorem joinedTilesFull178 (q : Places d a) (U : List (TileIndex178 d))
    (hf : 0 ≤ a.floor q.1) (hh : a.floor q.1 ≤ (G:ℝ)^250)
    (hG : (G:ℝ)^250 ≤ jetHeight d G) :
    joinedTiles178 d p v a Z M F q U ≤ fullJets d p v a Z M F q := by
  refine Probe.le_iff.mpr fun W u hu => ?_
  have hb := ((hasFullJets d p v a Z M F q).mp hu).1
  have hr := hb.post_tap (fun _ => Erdos366.Prefix.coord (Current d)
    (Erdos366.Prefix.red E F.divides))
  unfold joinedTiles178 Erdos366.Prefix.joined
  refine World.has_pull.mpr ⟨hb,?_⟩
  induction U with
  | nil => exact hr
  | cons j U ih =>
    rw [List.foldr_cons]
    refine World.has_sup.mpr ⟨ih,World.has_pull.mpr ⟨hr,?_⟩⟩
    unfold Erdos366.Scalar.jet
    rw [List.foldr_cons,List.foldr_nil]
    refine World.has_sup.mpr ⟨hr.post_tap (fun _ =>
      Erdos366.Prefix.read_coord (ModO E (v.val.resPrime.val^F.prec))
        (.inl (.inl j.1) : Current d)),?_⟩
    exact (World.has_pull.mp (hu.mono (tileFull178 d p v a Z M F j.1 j.2 q hf hh hG))).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tileBelow178
#print axioms Erdos366.Skeleton.Neutral.tileJet178
#print axioms Erdos366.Skeleton.Neutral.tileBelowPull178
#print axioms Erdos366.Skeleton.Neutral.tileFull178
#print axioms Erdos366.Skeleton.Neutral.TileIndex178
#print axioms Erdos366.Skeleton.Neutral.tileFamily178
#print axioms Erdos366.Skeleton.Neutral.joinedTiles178
#print axioms Erdos366.Skeleton.Neutral.joinedTilesFull178
