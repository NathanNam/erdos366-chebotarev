import SK1497Fields
import SK1497Alphabet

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) {cap : ℝ}
  (t : List (Move1493 d G cap))

def install1497 (W : ℝ) (p : Plan d G)
    (word : Fin p.A ≃ (Fin (G-1) → Alphabet d)) : Array1497 d p₀ t W where
  p := { p with
    width := fun a => W + ∑ i, if word a i ∈ zone1497 d then -reserveDepth d p₀ G else 0
    floor := fun a => (G:ℝ)^6 + ∑ i, levels1497 d t i (word a i) }
  word := word
  width _ := rfl
  top _ := rfl

variable {W : ℝ} (u : Array1497 d p₀ t W)

omit [IsGalois ℚ E] in
theorem rangeWidth1497 (a : Fin u.p.A) :
    |u.p.width a - W| ≤ (G:ℝ) * |reserveDepth d p₀ G| := by
  rw [u.width,add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g:=fun _ => |reserveDepth d p₀ G|) ?_).trans ?_
  · intro i _
    split
    · exact (abs_neg _).le
    · simp
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le G 1)) (abs_nonneg _)

omit [IsGalois ℚ E] in
theorem rangeFloor1497 (hp : 0 < cap) (a : Fin u.p.A) :
    |u.p.floor a - (G:ℝ)^6| ≤ cap * G := by
  rw [u.top,add_sub_cancel_left]
  have h (i : Fin (G-1)) := levelsRange1497 d t hp i (u.word a i)
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (h i).1)]
  refine (Finset.sum_le_sum fun i _ => (h i).2).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm cap]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le G 1)) hp.le

def bands1497 (sys : WindowPrice.System E) (M : Rows d) (h : Fin (Count d) → ℝ)
    (B R e : ℝ) : Prop :=
  let z : Fin u.p.A × Fin (Count d) → ℝ := fun i => u.p.floor i.1 + h i.2
  ∀ l : Fin (G^40), let w := tariff1493 d u.p p₀ M ((asFactors1497 d p₀ pr t u).width (l.val+1))
    (∀ i, w i ≤ B) ∧ edges203 G cap R e z
      (value228 (XZ d u.p) sys pr (l.val+1) M (debit228 d u.p id sys pr (l.val+1))) w 0

omit [IsGalois ℚ E] in
theorem liftBands1497 (sys : WindowPrice.System E) (M : Rows d) (h : Fin (Count d) → ℝ)
    {B R e : ℝ} (hg : 0 < G) (hp : 0 < cap) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ cap)
    (hb : bands1497 d p₀ pr t u sys M h B R e) :
    endData1493 d sys p₀ pr (asFactors1497 d p₀ pr t u) M h cap B R e := by
  obtain ⟨K,f,v,o,hk,hv,hz⟩ := expand1497 hg u.word (reserveOrder187 d)
    ((G:ℝ)^6) cap (levels1497 d t) h (levelsRange1497 d t hp) hh
  refine ⟨⟨K,f,v,o,(G:ℝ)^6,hk,hv,?_⟩,hb⟩
  intro z
  exact (congrArg (· + h z.2) (u.top z.1)).trans (hz z)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.install1497
#print axioms Erdos366.Skeleton.Neutral.rangeWidth1497
#print axioms Erdos366.Skeleton.Neutral.rangeFloor1497
#print axioms Erdos366.Skeleton.Neutral.bands1497
#print axioms Erdos366.Skeleton.Neutral.liftBands1497
