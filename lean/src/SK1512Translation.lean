import SK1512Present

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

variable (θ : ℝ)

def unitBand1512 : Band := ⟨1,2,one_pos,by norm_num⟩

omit [IsGalois ℚ E] [Fintype L] in
theorem zeroLeft1512 (G : ℕ) (l : L) (g : Gal(E/ℚ)) (C : ℝ) :
    ¬ Pattern left width C [entry1502 G 1 one_pos (l,g,unitBand1512)] := by
  intro h
  have z := (h.2 _ List.mem_cons_self).1
  simp only [left,entry1502,unitBand1512,one_mul,Real.log_one,lt_self_iff_false] at z

def translated1512 : Prop :=
  ∀ c, (original1511 B (sym c)).Perm (list1502 G (Real.exp θ) (Real.exp_pos θ) (now1512 d current c))

omit [IsGalois ℚ E] in
theorem zero1512 : translated1512 d B sym current 0 ↔ printed1512 d B sym current := by
  simp only [translated1512,printed1512,Real.exp_zero]

omit [IsGalois ℚ E] [Fintype L] in
theorem combineScale1512 {H : ℕ} (u : Fin H → ℝ) (b : Fin H) (z : L × Gal(E/ℚ) × Band) :
    Erdos366.Phases.shift u (b,entry1502 G (Real.exp θ) (Real.exp_pos θ) z) =
      entry1502 G (Real.exp (u b + θ)) (Real.exp_pos _) z := by
  simp only [Erdos366.Phases.shift,entry1502,Real.exp_add,mul_assoc]

omit [IsGalois ℚ E] in
theorem presentAt1512 (h : translated1512 d B sym current θ) (a : Fin G) (c : Alphabet d) :
    ((requested1510 B (sym c) a j).map (Erdos366.Phases.shift t)).Perm
      (list1502 G (Real.exp (t (site1512 B j a) + θ)) (Real.exp_pos _) (now1512 d current c)) := by
  rw [requestMap1511,List.map_map]
  refine ((h c).map (Erdos366.Phases.shift t ∘ Prod.mk (site1512 B j a))).trans ?_
  rw [list1502,list1502,List.map_map]
  have he : (Erdos366.Phases.shift t ∘ Prod.mk (site1512 B j a)) ∘
      entry1502 (E := E) (L := L) G (Real.exp θ) (Real.exp_pos θ) =
      entry1502 G (Real.exp (t (site1512 B j a) + θ)) (Real.exp_pos _) :=
    funext fun z => combineScale1512 (G := G) θ t (site1512 B j a) z
  rw [he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unitBand1512
#print axioms Erdos366.Skeleton.Neutral.zeroLeft1512
#print axioms Erdos366.Skeleton.Neutral.translated1512
#print axioms Erdos366.Skeleton.Neutral.zero1512
#print axioms Erdos366.Skeleton.Neutral.combineScale1512
#print axioms Erdos366.Skeleton.Neutral.presentAt1512
