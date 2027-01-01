import SK911End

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


open Finset Sensor WindowPrice
variable {D : Type} [Fintype D] {n : ℕ} (I : D → Band) (g : Factor)
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000


def lag912 (c : Column911 D n) (k : ℕ) : ℕ := n-k-c.2.val c.1

def edge912 (t : ℝ) (c : Column911 D n) (k : ℕ) : ℝ :=
  if k ≤ n then (slot905 I g (place911 c k).val c.1).lo / (1+t*lag912 c k)
  else (slot905 I g c.2.val c.1).hi

theorem pos912 {t : ℝ} (ht : 0 ≤ t) (c : Column911 D n) (k : ℕ) :
    0 < edge912 I g t c k := by
  unfold edge912
  split
  · exact div_pos (Band.pos _) (by positivity)
  exact Band.hi_pos _

theorem active912 (t : ℝ) (c : Column911 D n) (k : ℕ) (hk : k ≤ n) (h : n-k ≤ c.2.val c.1) :
    edge912 I g t c k = (slot905 I g (place911 c k).val c.1).lo ∧
    edge912 I g t c (k+1) = (slot905 I g (place911 c k).val c.1).hi := by
  constructor
  · simp [edge912,hk,lag912,Nat.sub_eq_zero_of_le h]
  rcases hk.eq_or_lt with he|he
  · subst k
    simp [edge912,last911]
  have h' : n-(k+1) ≤ c.2.val c.1 := by omega
  rw [seam911 I g c k he h]
  simp [edge912,show k+1 ≤ n from he,lag912,Nat.sub_eq_zero_of_le h']

theorem early912 {t : ℝ} (ht : 0 < t) (c : Column911 D n) (k : ℕ) (h : c.2.val c.1 < n-k) :
    edge912 I g t c k < edge912 I g t c (k+1) ∧
    edge912 I g 0 c k = edge912 I g 0 c (k+1) := by
  have hk : k+1 ≤ n := by omega
  have he : lag912 c (k+1) < lag912 c k := by unfold lag912;omega
  simp only [edge912,ite_eq_left hk,ite_eq_left (show k ≤ n by omega),early911 c k h,
    zero_mul,add_zero,div_one,and_true]
  exact div_lt_div_of_pos_left (Band.pos _) (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr he) ht) _)

theorem increasing912 {t : ℝ} (ht : 0 < t) (c : Column911 D n) (k : ℕ) (hk : k ≤ n) :
    edge912 I g t c k < edge912 I g t c (k+1) := by
  by_cases h : n-k ≤ c.2.val c.1
  · obtain ⟨h₁,h₂⟩ := active912 I g t c k hk h
    rw [h₁,h₂]
    exact Band.lt _
  exact (early912 I g ht c k (lt_of_not_ge h)).1

theorem continuity912 (c : Column911 D n) (k : ℕ) :
    Tendsto (fun t => edge912 I g t c k) (𝓝[>] 0) (𝓝 (edge912 I g 0 c k)) := by
  unfold edge912
  by_cases h : k ≤ n
  · simp only [ite_eq_left h]
    have hs : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact tendsto_const_nhds.div ((hs.mul_const _).const_add _) (by simp)
  simp only [ite_eq_right h]
  exact tendsto_const_nhds

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lag912
#print axioms Erdos366.Skeleton.Neutral.edge912
#print axioms Erdos366.Skeleton.Neutral.pos912
#print axioms Erdos366.Skeleton.Neutral.active912
#print axioms Erdos366.Skeleton.Neutral.early912
#print axioms Erdos366.Skeleton.Neutral.increasing912
#print axioms Erdos366.Skeleton.Neutral.continuity912
