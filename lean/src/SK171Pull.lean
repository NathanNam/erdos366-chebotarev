import SK171Tiles
import SK148Cap
import AB20Local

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

private theorem foldContains {A B : Type*} [SemilatticeSup B] (J : A → B) (T : B)
    (R : List A) :
    T ≤ R.foldr (fun r Q => J r ⊔ Q) T ∧
      ∀ r ∈ R, J r ≤ R.foldr (fun r Q => J r ⊔ Q) T := by
  induction R with
  | nil => exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons r R ih =>
    rw [List.foldr_cons]
    refine ⟨ih.1.trans le_sup_right, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hm
    · exact le_sup_left
    · exact (ih.2 j hm).trans le_sup_right

/- Restrict the supported profile to the half-open cell without changing
the frame precision, root, or input quotient. -/
omit [NeZero M] in
private theorem tileBelow (j : PriorTile d i) (r : LiveRun d)
    (hg : r.val.1 = tileAut d i j) (hq : runOrder d r = tileOrder d i j)
    (hs : (tileBands d i v.val.resPrime).active j ⊆ runBand d r)
    (htop : d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤ Erdos366.Rho.top v.val.resPrime F.N F.prec F.root) :
    Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v.val) (tileAut d i j) 0
      (tileOrder d i j) F.prec F.root
      (Erdos366.Cells.depth ((tileBands d i v.val.resPrime).active j) ((G:ℝ)^60)) ≤
      rawJet d p v a Z M F r 0 ((G:ℝ)^60) := by
  have hh : 0 ≤ (G:ℝ)^60 := by positivity
  have hb := singleBand (runLeft d r) hh htop
  have hle : Erdos366.Cells.depth ((tileBands d i v.val.resPrime).active j) ((G:ℝ)^60) ≤
      rise 0 ((G:ℝ)^60) (runBand d r) := by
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
    F.prec F.root 0 r.val.1 a.pos (hj.trans (runBound d r)) F.many (runBound d r)
    F.padded F.above (isBand_Icc (runLeft d r) _) hb ?_ hle
  refine ⟨depth_window ((tileBands d i v.val.resPrime).band j) hh,
    .of_forall fun z hz => Set.indicator_of_notMem (fun h => hz (hs h)) _, ?_⟩
  filter_upwards [hb.2.2] with z hz
  intro h
  exact (mul_le_mul_of_nonneg_left (hle z) ((runLeft d r).le.trans h.1)).trans (hz h)

/-- Each positive cell may use any compatible live run of its own letter.
Runs may be reused, and no order agreement is needed between the lists. -/
theorem tilePull (U : List (PriorTile d i))
    (htile : ∀ j : PriorTile d i, ∃ r : LiveRun d,
      r.val.2.2.2 = i ∧ r.val.1 = tileAut d i j ∧ runOrder d r = tileOrder d i j ∧
      (tileBands d i v.val.resPrime).active j ⊆ runBand d r)
    (htop : ∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
      Erdos366.Rho.top v.val.resPrime F.N F.prec F.root) :
    Erdos366.Scalar.onMod Z a.out (tileBands d i v.val.resPrime) (Erdos366.SplitDigits.incl v.val)
      (tileAut d i) (tileOrder d i) F.prec F.root 0 U ((G:ℝ)^60) F.divides ≤
      priorJets d p v a Z M F (.inl (.inl i)) := by
  let R := (everyRun d).filter (fun r => decide (onX d (jetKey d r) = .inl (.inl i)))
  let J := fun r : LiveRun d => (rawJet d p v a Z M F r 0 ((G:ℝ)^60)).pull (up 0)
    (fun _ => (Jets.reduce F.divides).toAddMonoidHom)
  have h := foldContains J (Probe.tap (up 0)) R
  unfold Erdos366.Scalar.onMod Erdos366.Scalar.jet
  induction U with
  | nil =>
    rw [List.foldr_nil, Probe.pull_tap]
    exact h.1
  | cons j U ih =>
    obtain ⟨r,hi,hg,hq,hs⟩ := htile j
    have hr : r ∈ R := List.mem_filter.mpr ⟨listed d r, decide_eq_true (by
      change Sum.inl (Sum.inl r.val.2.2.2) = (Sum.inl (Sum.inl i) : Alphabet d)
      rw [hi])⟩
    rw [List.foldr_cons, Probe.pull_sup]
    exact sup_le ih ((Probe.pull_mono _
      (tileBelow d p v a Z M F i j r hg hq hs (htop r))).trans (h.2 r hr))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tilePull
