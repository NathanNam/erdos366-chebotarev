import SK266Code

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

def leaves267 (t : ℝ) : Read Z.series (fun _ => (p.pkt a c).env) :=
  Finset.univ.sup fun l => Finset.univ.sup fun b =>
    Read.tap (up t) (fun _ => (p.pkt a c).leaf l b)

def entropy267 : ℝ :=
  ∑ l, ∑ b, (p.tag l).mass * Real.log (Set.range ((p.pkt a c).leaf l b)).ncard

def length267 (s : ℝ) (hs : 0 < s) (U : Labels E L) : ℝ :=
  ∑ z ∈ U, logSize (expanded d z.1 z.2.2 s hs G) * (p.tag z.1).mass

def allLength267 : ℝ :=
  length267 d p p.κ₀ p.pos (now d p c) + length267 d p 1 one_pos (p.old a)

theorem cap267 (s : ℝ) (hs : 0 < s) (U : Labels E L) :
    capWindows d p s hs U = length267 d p s hs U * (G:ℝ)^300 := by
  rw [capWindows, length267,Finset.sum_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leaves267
#print axioms Erdos366.Skeleton.Neutral.entropy267
#print axioms Erdos366.Skeleton.Neutral.length267
#print axioms Erdos366.Skeleton.Neutral.allLength267
#print axioms Erdos366.Skeleton.Neutral.cap267
