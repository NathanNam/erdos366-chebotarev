import SK170XZScale

/-! Transport the unprimed marker supply along the actual projection from
the joint assignment to the first family. The scale in this statement is
exactly that of reducedPrior. No reading of the prefix is used. -/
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
variable (Z : ScaledModel v.val a.κ₀)

theorem supplyXZ (m u : ℝ) (hc : markerClause d a) (hG : 0 < G) (hm : 0 ≤ m) (hu : 0 < u)
    (g : Gal(E/ℚ)) (aa bb : ℕ) (hr : markRun d g aa bb) (i : ↥d.positiveMass)
    (hj : 0 < counts d.marked i.val g (d.mesh.z aa))
    (N prec root : ℕ) (hn : 1 ≤ N) (hp : Fintype.card L + N - 1 ≤ prec)
    (ha : prec < root)
    (ht : d.mesh.z bb * (m / jetLoss d) ≤ Erdos366.Rho.top v.val.resPrime N prec root)
    (α : Fin a.A) (k : Fin (batch G)) :
    ((Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v.val) g 0
      (counts d.marked i.val g (d.mesh.z aa)) prec root
      (OAI.NumberTheory.Beal.Profile.rise 0 (m/jetLoss d)
        (Set.Icc (d.mesh.z aa) (d.mesh.z bb)))).read
      (fun _ z => modO (v.val.resPrime.val^prec)
        ((XZ d a).value α k (.inl (.inl i)) z)) : Read Z.series (fun _ => (XZ d a).env)) ≤
      ((XZ d a).background.scale (usedFraction G m u) +
        (XZ d a).markers.scale (m/(G:ℝ)^300)).read Z := by
  have hs : 0 < usedFraction G m u :=
    lt_of_lt_of_le (show 0 < u / (G:ℝ)^250 by positivity) (le_max_right _ _)
  have hms : m ≤ usedFraction G m u * (G:ℝ)^300 :=
    (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have h := hc v.val a.κ₀ a.pos Z (usedFraction G m u) m hs hm hms
    g aa bb hr i hj N prec root hn hp ha
  dsimp only at h
  rw [div_self a.pos.ne',one_mul,one_mul] at h
  have hx := (h ht α k).1
  rw [WindowPrice.Test.read_add] at hx
  have hx' := hx.trans (sup_le_sup_left (scaledOwnBound d p v a Z m hG α i) _)
  rw [← WindowPrice.Test.read_add] at hx'
  have hfull := (Read.comap_mono (.of_forall fun _ => takeFirst_local d a) hx').trans
    (scaledFirstToXZ d p v a Z _ _)
  let c : Current d := .inl (.inl i)
  have htyped : (first d a).env.Typed a.out
      (fun z => modO (v.val.resPrime.val^prec) ((first d a).value α k c z)) :=
    fun _ _ he => congrArg (modO _) ((first d a).typed α k c he)
  unfold jetReading at hfull
  erw [Read.comap_read (.of_forall fun _ => takeFirst_local d a)
    (.of_forall fun _ => htyped)] at hfull
  exact hfull

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplyXZ
