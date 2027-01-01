import DB12Pool
import DD12Index
import SK141Model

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


open Erdos366.RegisterGate Erdos366.CommonCuts
open Erdos366.UniformStep (width)
open Erdos366.ShadowGate (marker)
set_option maxHeartbeats 900000
set_option maxRecDepth 13000
variable {β : Type} {k : ℕ} {C : ℝ}

def stamp1519 (G : ℕ) (r : Entry β E) : Entry β E :=
  { r with height := marker G, floor := by unfold marker; positivity }

variable (G : ℕ) (P : Pair β E → Fin (k+1) → List (Entry β E))

def patterns1519 (i : Pair β E) (s : Fin (k+1)) :=
  (P i s).map (stamp1519 G)

omit [IsGalois ℚ E]

theorem apart1519 (z : ℝ) (R : List (Entry β E)) :
    Apart left width z (R.map (stamp1519 G)) ↔ Apart left width z R := by
  induction R generalizing z with
  | nil => exact Iff.rfl
  | cons r rs ih =>
    rw [List.map_cons, Apart, Apart, ih]
    exact Iff.rfl

theorem pattern1519 (ok : ∀ i s, Pattern left width C (P i s)) :
    ∀ i s, Pattern left width C (patterns1519 G P i s) := by
  intro i s
  refine ⟨(apart1519 G 0 (P i s)).2 (ok i s).1, ?_⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact (ok i s).2 q hq

theorem budget1519 (J : List (Pair β E)) (e : ℕ) :
    Erdos366.CommonCuts.budget J (patterns1519 G P) e k =
      Erdos366.CommonCuts.budget J P e k := by
  simp only [Erdos366.CommonCuts.budget, patterns1519, List.length_map]

theorem labels1519 (h : ∀ i s, ∀ r ∈ P i s, (r.leaf,r.aut) = i) :
    ∀ i s, ∀ r ∈ patterns1519 G P i s, (r.leaf,r.aut) = i := by
  intro i s r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact h i s q hq

theorem blank1519 (h : ∀ i, P i 0 = []) : ∀ i, patterns1519 G P i 0 = [] := by
  intro i
  rw [patterns1519, h, List.map_nil]

theorem heights1519 : ∀ i s, ∀ r ∈ patterns1519 G P i s, r.height = marker G := by
  intro i s r hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem skips1519 (z : ℝ) (R : List (Entry β E)) :
    skips left width z (R.map (stamp1519 G)) = skips left width z R := by
  induction R generalizing z with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, skips, skips, ih]
    rfl

theorem cuts1519 (i : Pair β E) :
    cuts left width (patterns1519 G P i) = cuts left width (P i) := by
  simp only [cuts, patterns1519, skips1519]

theorem pool1519 (i : Pair β E) (D : ℕ → ℝ) (e n : ℕ) :
    pool left width (patterns1519 G P i) D e n = pool left width (P i) D e n := by
  rw [pool, pool, Erdos366.CommonCuts.common, Erdos366.CommonCuts.common, cuts1519]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stamp1519
#print axioms Erdos366.Skeleton.Neutral.patterns1519
#print axioms Erdos366.Skeleton.Neutral.apart1519
#print axioms Erdos366.Skeleton.Neutral.pattern1519
#print axioms Erdos366.Skeleton.Neutral.budget1519
#print axioms Erdos366.Skeleton.Neutral.labels1519
#print axioms Erdos366.Skeleton.Neutral.blank1519
#print axioms Erdos366.Skeleton.Neutral.heights1519
#print axioms Erdos366.Skeleton.Neutral.skips1519
#print axioms Erdos366.Skeleton.Neutral.cuts1519
#print axioms Erdos366.Skeleton.Neutral.pool1519
