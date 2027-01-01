import SK162Bill
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)
attribute [local instance] Erdos366.Columns.library_profiles

variable (a : Plan d G) (p : Nat.Primes) (v : PPlace E p.val)
  (Z : ScaledModel v.val a.κ₀) (α : Fin a.A) (j : Current d)
  (k : Fin (batch G)) (z w : L × Gal(E/ℚ) × Band)

/-- The actual projected marker, retaining its automorphism and sector. -/
def markerWin : Win E (first d a).env :=
  let piece := a.pkt α (onX d j)
  let f := RingOfIntegers.mapRingHom z.2.1.toRingHom
  Win.marker (a.tag z.1) (fun x => f (piece.leaf z.1 k (x (α,j))))
    (fun _ _ he => congrArg f (piece.ht z.1 k (he (α,j))))

def markerRead (s : ℝ) (hs : 0 < s) (V : Labels E L) :
    Read Z.series (fun _ => (first d a).env) :=
  V.sup fun r => univ.sup fun h =>
    (markerWin d a α j h r).read Z (expanded d r.1 r.2.2 s hs G) (markerTop d p) 0

def liveMarkers : Read Z.series (fun _ => (first d a).env) :=
  markerRead d a p v Z α j a.κ₀ a.pos (now d a (onX d j))

def priorMarkers : Read Z.series (fun _ => (first d a).env) :=
  markerRead d a p v Z α j 1 one_pos (a.old α)

omit [IsGalois ℚ E] in
theorem marker_read_scale (hG : 0 < G) (s : ℝ) (hs : 0 < s) (V : Labels E L) :
    ((project d a (onX d) α j (windows d a α (onX d j) ((G:ℝ)^300) s hs V)).scale
        (markerTop d p / (G:ℝ)^300)).read Z = markerRead d a p v Z α j s hs V := by
  have ht : (G:ℝ)^300 ≠ 0 := by positivity
  simp only [project,windows,Test.win,map_sum,Test.read_sum,markerRead]
  refine Finset.sup_congr rfl fun z _ => Finset.sup_congr rfl fun k _ => ?_
  change ((Test.run (.win (markerWin d a α j k z) (expanded d z.1 z.2.2 s hs G)) ((G:ℝ)^300)).scale
    (markerTop d p / (G:ℝ)^300)).read Z = _
  rw [Test.scale_run,div_mul_cancel₀ _ ht,Test.read_run,Cmd.read,Win.slope_one (by rfl)]

omit [IsGalois ℚ E] in
theorem allMarkers_read (hG : 0 < G) :
    ((first d a).markers.scale (markerTop d p / (G:ℝ)^300)).read Z =
      univ.sup fun α => univ.sup fun j =>
        liveMarkers d a p v Z α j ⊔ priorMarkers d a p v Z α j := by
  unfold Calibration.first Calibration.restrictTo
  simp only [map_sum,map_add,Test.read_sum,Test.read_add]
  refine Finset.sup_congr rfl fun α _ => Finset.sup_congr rfl fun j _ => ?_
  exact congrArg₂ (· ⊔ ·) (marker_read_scale d a p v Z α j hG _ _ _)
    (marker_read_scale d a p v Z α j hG _ _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerWin
#print axioms Erdos366.Skeleton.Neutral.markerRead
#print axioms Erdos366.Skeleton.Neutral.liveMarkers
#print axioms Erdos366.Skeleton.Neutral.priorMarkers
#print axioms Erdos366.Skeleton.Neutral.marker_read_scale
#print axioms Erdos366.Skeleton.Neutral.allMarkers_read
