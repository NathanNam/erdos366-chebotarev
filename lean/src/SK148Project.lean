import SK148Mark
import SK148Runs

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

/-- One primed component on the common quotient. -/
def coordinateMap : (Current d → ModO E m) →+ ModO E (v.val.resPrime.val^F.prec) where
  toFun x := Jets.reduce F.divides (x (jetKey d r))
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

def primedSignal :=
  literal (first d a) q.1 q.2 (fun t => if jetKey d r = t then 1 else 0)

omit [IsGalois ℚ E] [NeZero m] in
theorem coordinateEq (u : (first d a).Ω) :
    coordinateMap d p v m F r (tupleValue d m (first d a) q.1 q.2 u) =
    modO (v.val.resPrime.val^F.prec) ((primedSignal d a r q).x u) :=
  Jets.reduce_modO F.divides ((primedSignal d a r q).x u)

def rawJet (D H : ℝ) :=
  Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v.val)
    r.val.1 D (runOrder d r) F.prec F.root
      (OAI.NumberTheory.Beal.Profile.rise 0 H (runBand d r))

def markerClause : Prop :=
  jetSupply d (first d a) a.κ₀ (own d a) (currentOnly d a)

omit [NeZero m] in
theorem singleSupply (hc : markerClause d a) :
    jetReading d (first d a) Z r.val.1 (runOrder d r) F.prec F.root
      (runBand d r) (jetHeight d G) (primedSignal d a r q).x ≤
      (base (first d a) b.pr l).read Z := by
  have hr := hc v.val a.κ₀ a.pos Z 1 ((G:ℝ)^300) one_pos (by positivity)
    (by rw [one_mul]) r.val.1 _ _ r.property.1 r.val.2.2.2 r.property.2
    F.N F.prec F.root F.many F.padded F.above
  have ht : d.mesh.z r.val.2.2.1 * jetHeight d G ≤ Erdos366.Rho.top v.val.resPrime F.N F.prec F.root :=
    (mul_le_mul_of_nonneg_right (runRight d r)
      (by unfold jetHeight jetLoss; positivity)).trans F.enough
  dsimp only at hr
  rw [div_self a.pos.ne',one_mul,one_mul] at hr
  exact (hr ht q.1 q.2).2.trans (markerBase d b p v a l Z)

end
end Erdos366.Skeleton.Neutral
