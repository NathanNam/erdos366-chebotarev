import SK170XZ
import SK170Tap
import SK170Fine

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

/-- Exactly the scaled background and markers in the reduced prior.
The prefix observations are still absent. -/
def beforePrefixes : WindowPrice.Test E (XZ d a).env :=
  let m := jetLoss d * (G:ℝ)^60
  (XZ d a).background.scale (usedFraction G m ((G:ℝ)^60)) +
    (XZ d a).markers.scale (m / (G:ℝ)^300)

/-- Group only the positive runs of the given unprimed output. The other
coordinates have just the floor observation. -/
def priorJets (c : Alphabet d) : Probe Z.series a.out (fun _ => ModO E M) :=
  ((everyRun d).filter (fun r => decide (onX d (jetKey d r) = c))).foldr
    (fun r J => ((rawJet d p v a Z M F r 0 ((G:ℝ)^60)).pull (up 0)
      (fun _ => (Jets.reduce F.divides).toAddMonoidHom)) ⊔ J)
    (Probe.tap (up 0))

theorem priorJetSupply (hc : markerClause d a) (hG : 0 < G)
    (htop : ∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
        Erdos366.Rho.top v.val.resPrime F.N F.prec F.root)
    (α : Fin a.A) (k : Fin (batch G)) (c : Alphabet d) :
    (priorJets d p v a Z M F c).read (fun _ z => modO M ((XZ d a).value α k c z)) ≤
      (beforePrefixes d a).read Z := by
  let w := (XZ d a).value α k c
  have hw := (XZ d a).typed α k c
  have wt : ∀ᶠ _ in (Z.U : Filter Z.ι), (XZ d a).env.Typed a.out (fun z => modO M (w z)) :=
    .of_forall fun _ => hw.post (modO M)
  let J := fun r : LiveRun d => (rawJet d p v a Z M F r 0 ((G:ℝ)^60)).pull (up 0)
      (fun _ => (Jets.reduce F.divides).toAddMonoidHom)
  have one (r : LiveRun d) (hr : onX d (jetKey d r) = c) :
      (J r).read (fun _ z => modO M (w z)) ≤ (beforePrefixes d a).read Z := by
    unfold J
    rw [singlePull_read Z a.out F.divides _ w hw]
    have he : jetLoss d * (G:ℝ)^60 / jetLoss d = (G:ℝ)^60 :=
      mul_div_cancel_left₀ _ (by unfold jetLoss; positivity)
    have h := supplyXZ d p v a Z (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60) hc hG
      (by unfold jetLoss; positivity) (by positivity) r.val.1 _ _ r.property.1
      r.val.2.2.2 r.property.2 F.N F.prec F.root F.many F.padded F.above
      (by rw [he]; exact htop r) α k
    rw [he] at h
    unfold w
    rw [← hr]
    exact h
  suffices go : ∀ R : List (LiveRun d), (∀ r ∈ R, onX d (jetKey d r) = c) →
      ((R.foldr (fun r Q => J r ⊔ Q) (Probe.tap (up 0))).read
        (fun _ z => modO M (w z)) : Read Z.series (fun _ => (XZ d a).env)) ≤
        (beforePrefixes d a).read Z by
    exact go _ fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  intro R
  induction R with
  | nil =>
    intro _
    rw [List.foldr_nil,Probe.read_tap wt,up_zero,Read.tap_zero]
    exact bot_le
  | cons r R ih =>
    intro hr
    rw [List.foldr_cons, Probe.read_sup wt]
    exact sup_le (one _ (hr r (by simp))) (ih (fun i h => hr i (List.mem_cons_of_mem _ h)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.beforePrefixes
#print axioms Erdos366.Skeleton.Neutral.priorJets
#print axioms Erdos366.Skeleton.Neutral.priorJetSupply
