import SK1511End
import SK1509Aligned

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 3900000
set_option maxRecDepth 13500

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
  (t : Fin (lengthOf B) → ℝ) (p₀ : ℕ → ℕ) {cap W C : ℝ}
  (r : List (Move1493 d G cap)) (j : Fin (G^2)) (q : Array1497 d p₀ r W)
  (current : ↥d.positiveMass → Labels E L)

def now1512 : Alphabet d → Labels E L :=
  Sum.elim (Sum.elim current (fun _ => ∅)) (fun _ => ∅)

def printed1512 : Prop :=
  ∀ c, (original1511 B (sym c)).Perm (list1502 G 1 one_pos (now1512 d current c))

def site1512 (a : Fin G) := candidate (budget B.J B.P e k) a j

omit [IsGalois ℚ E] [Fintype L] in
theorem scaled1512 {H : ℕ} (u : Fin H → ℝ) (b : Fin H) (z : L × Gal(E/ℚ) × Band) :
    Erdos366.Phases.shift u (b,entry1502 G 1 one_pos z) =
      entry1502 G (Real.exp (u b)) (Real.exp_pos _) z := by
  simp only [Erdos366.Phases.shift,entry1502,one_mul]

omit [IsGalois ℚ E] in
theorem present1512 (h : printed1512 d B sym current) (a : Fin G) (c : Alphabet d) :
    ((requested1510 B (sym c) a j).map (Erdos366.Phases.shift t)).Perm
      (list1502 G (Real.exp (t (site1512 B j a))) (Real.exp_pos _) (now1512 d current c)) := by
  rw [requestMap1511,List.map_map]
  refine ((h c).map (Erdos366.Phases.shift t ∘ Prod.mk (site1512 B j a))).trans ?_
  rw [list1502,list1502,List.map_map]
  have he : (Erdos366.Phases.shift t ∘ Prod.mk (site1512 B j a)) ∘ entry1502 (E := E) (L := L) G 1 one_pos =
      entry1502 G (Real.exp (t (site1512 B j a))) (Real.exp_pos _) :=
    funext fun z => scaled1512 (G := G) t (site1512 B j a) z
  rw [he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.now1512
#print axioms Erdos366.Skeleton.Neutral.printed1512
#print axioms Erdos366.Skeleton.Neutral.site1512
#print axioms Erdos366.Skeleton.Neutral.scaled1512
#print axioms Erdos366.Skeleton.Neutral.present1512
