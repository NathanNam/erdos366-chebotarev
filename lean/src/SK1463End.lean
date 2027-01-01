import SK1462End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {k : ℕ} (s : Spacing.Data k)

def kernel1463 (i j : Fin k) : ℝ :=
  if i = j then 0 else rawBetween (interval802 s i) (interval802 s j)

def total1463 (U : Finset (Fin k)) : ℝ := ∑ i ∈ U, s.m i

def potential1463 (U : Finset (Fin k)) : ℝ :=
  ((∑ i ∈ U, rawOne (s.q i,s.p i)) -
    (∑ i ∈ U, ∑ j ∈ U, kernel1463 s i j)/2)/2 +
    total1463 s U * log (total1463 s U)/2

theorem rectangle1463 (U V : Finset (Fin k))
    (h : ∀ i ∈ U, ∀ j ∈ V, i < j) :
    (∑ i ∈ U, ∑ j ∈ V, kernel1463 s i j) ≤
      cell1461 0 (total1463 s U) (total1463 s V) := by
  rcases U.eq_empty_or_nonempty with hu|hu
  · simp [hu,total1463,cell1461,change778]
  let t := U.max' hu
  have hl (i) (hi : i ∈ U) : s.b i ≤ s.b t := by
    rcases (show i ≤ t from le_max' U i hi).eq_or_lt with he|he
    · rw [he]
    exact (order784 s he).trans (s.width _).le
  have hr (j) (hj : j ∈ V) : s.b t ≤ s.a j := order784 s (h _ (max'_mem _ hu) j hj)
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_))
    (rect1462 s U V (s.b t) hl hr)
  have he := h i hi j hj
  rw [kernel1463,ite_eq_right he.ne,← pair802 s he,Spacing.Data.pair,
    integral786 (s.width i) (order784 s he) (s.width j)]
  rfl

theorem super1463 (U V : Finset (Fin k))
    (h : ∀ i ∈ U, ∀ j ∈ V, i < j) :
    potential1463 s U + potential1463 s V ≤ potential1463 s (U ∪ V) := by
  have hd : Disjoint U V := disjoint_left.mpr fun i hi hj => (h i hi i hj).false
  have hs : (∑ i ∈ V, ∑ j ∈ U, kernel1463 s i j) =
      ∑ i ∈ U, ∑ j ∈ V, kernel1463 s i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [kernel1463,kernel1463,ite_eq_right (h i hi j hj).ne',
      ite_eq_right (h i hi j hj).ne,rawSymm]
  have hx := rectangle1463 s U V h
  rw [contact1461] at hx
  have ht : total1463 s (U ∪ V) = total1463 s U + total1463 s V := sum_union hd
  simp only [potential1463,ht,sum_union hd,sum_add_distrib]
  linarith only [hs,hx]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.kernel1463
#print axioms Erdos366.Skeleton.Neutral.total1463
#print axioms Erdos366.Skeleton.Neutral.potential1463
#print axioms Erdos366.Skeleton.Neutral.rectangle1463
#print axioms Erdos366.Skeleton.Neutral.super1463
