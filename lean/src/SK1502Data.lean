import SK1500Normal
import SK1495Paired
import SK231Psi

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


open Erdos366.BillIdentity Erdos366.RegisterGate Erdos366.ShadowGate
open Erdos366.UniformStep WindowPrice
open scoped BigOperators NumberField
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000

def entry1502 (G : ℕ) (s : ℝ) (hs : 0 < s) (r : L × Gal(E/ℚ) × Band) : Entry L E where
  leaf := r.1
  aut := r.2.1
  lo := s * r.2.2.lo
  hi := s * r.2.2.hi
  height := marker G
  pos := mul_pos hs r.2.2.pos
  order := mul_le_mul_of_nonneg_left r.2.2.lt.le hs.le
  floor := by unfold marker; positivity

def list1502 (G : ℕ) (s : ℝ) (hs : 0 < s) (U : Labels E L) : List (Entry L E) :=
  U.toList.map (entry1502 G s hs)

variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (i : Alphabet d)

def entries1502 (j : J) : List (Entry L E) :=
  list1502 G p.κ₀ p.pos (now d p (e.symm (i,j)).2) ++ list1502 G 1 one_pos (p.old (e.symm (i,j)).1)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entry1502
#print axioms Erdos366.Skeleton.Neutral.list1502
#print axioms Erdos366.Skeleton.Neutral.entries1502
