import SK1513Width
import SK1505End
import SK1497End
import DE12Path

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


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Module
open scoped NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  (p₀ : ℕ → ℕ) (cap W : ℝ)
  (start : Fin (G+1) → Cell1504 G δ tag I tree)
  (current : ↥d.positiveMass → Labels E L)

omit [NumberField E] [IsGalois ℚ E] in
theorem idBij1515 (m : ℕ) : Function.Bijective (1 : Matrix (Fin m) (Fin m) (𝓞 E)).mulVec := by
  have h : (1 : Matrix (Fin m) (Fin m) (𝓞 E)).mulVec = id := by
    funext z
    exact Matrix.one_mulVec z
  rw [h]
  exact Function.bijective_id

abbrev words1515 (G : ℕ) := Fin (G-1) → Alphabet d

def initialWord1515 (z : words1515 d G) (b : Alphabet d) : Fin G → Alphabet d :=
  put1509 0 z b

def allWidths1515 (z : words1515 d G) :=
  W + ∑ i, if z i ∈ zone1497 d then -reserveDepth d p₀ G else 0

def rawPlan1515 : Plan d G where
  A := Fintype.card (words1515 d G)
  many := Fintype.card_pos
  out := rootSector tree
  tag := tag
  pkt a b := piece1505 (start (reserveIndex1513 d
    (initialWord1515 d ((Fintype.equivFin (words1515 d G)).symm a) b)))
  mix := 1
  unimodular := idBij1515 (E := E) _
  width a := allWidths1515 d p₀ W ((Fintype.equivFin (words1515 d G)).symm a)
  reserveWidth a _ :=
    allWidths1515 d p₀ W ((Fintype.equivFin (words1515 d G)).symm a) - reserveDepth d p₀ G
  floor _ := (G:ℝ)^6
  κ₀ := 1
  pos := one_pos
  current := current
  old _ := ∅

def rawSchedule1515 : Schedule1497 d p₀ cap G W := fun r _ =>
  install1497 d p₀ r W (rawPlan1515 d p₀ W start current)
    (Fintype.equivFin (words1515 d G)).symm

omit [IsGalois ℚ E] in
theorem rawReserve1515 (r : List (Move1493 d G cap)) (j : Fin (G^2)) :
    let p := (rawSchedule1515 d p₀ cap W start current r j).p
    ∀ a c, p.reserveWidth a c = p.width a - reserveDepth d p₀ G := by
  intro p a c
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.idBij1515
#print axioms Erdos366.Skeleton.Neutral.words1515
#print axioms Erdos366.Skeleton.Neutral.initialWord1515
#print axioms Erdos366.Skeleton.Neutral.allWidths1515
#print axioms Erdos366.Skeleton.Neutral.rawPlan1515
#print axioms Erdos366.Skeleton.Neutral.rawSchedule1515
#print axioms Erdos366.Skeleton.Neutral.rawReserve1515
