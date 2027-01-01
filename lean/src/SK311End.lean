import SK311Step
import SK310End
import SK154End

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


open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open Global366.RealLocal
open scoped BigOperators

open Global366.GainLink

theorem installed311 (hi : Imaginary E) (hx : Nonrational x y)
    (T : Family E) (hT : Wdata x y T) (hst : SlotStable x y T)
    (hn : 0 < n) (he : Even n) :
    ∃ p : Presentation x y (letters310 E Unit n) Unit (Diagonal.Leaves n) n,
      p.Regular ∧ p.mesh = d.mesh ∧
      port249 p p.mesh () 1 = outside307 (x/y) d.mesh ∧
      ∃ b : Stage p, inputs p b ∧ b.family = T := by
  obtain ⟨p,hp,hs,hr,_⟩ := insert310 (scalar311 (x/y)) n d.mesh hx
    (allSteps311 d hn) (size311 hn (x/y))
  have eq : port249 p p.mesh () 1 = outside307 (x/y) d.mesh := by
    funext φ m
    rw [port249,hs,hp]
    simp [scalar311,outside307,order221,markOrder]
  obtain ⟨Y,hY⟩ := p.exact_family hT
  let t := fun (_ : E →ₐ[ℚ] ℂ) (_ : letters310 E Unit n) => p.Λ⁻¹
  have ht : p.positiveBound t := p.positive_bound t (weighted_of_operator p.rows p.bound)
  obtain ⟨s,hs'⟩ := stageExistence E hi x y hx T hT hst n hn he
    _ _ _ p hr Y hY t ht
  exact ⟨p,hr,hp,eq,s 0,hs'.admissible p T Y t s hT hst hY 0,hs'.family 0⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.installed311
