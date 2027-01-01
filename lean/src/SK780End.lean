import SK779End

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


open Finset
set_option maxHeartbeats 2700000
set_option maxRecDepth 14500
variable {D : Type} [LinearOrder D] (l u : D → ℝ) (hw : ∀ i, l i ≤ u i)
    (ho : ∀ i j, i < j → u i ≤ l j) {t : ℝ}
include hw ho

theorem strip780 (ht : 0 < t) (i : D) (S : Finset D)
    (b : ℝ) (hb : u i ≤ b) (hs : ∀ j ∈ S, b ≤ l j) :
    (∑ j ∈ S, change778 (loss777 t) (l j - u i) (u i - l i) (u j - l j)) ≤
      loss777 t (b - u i) - loss777 t (b - l i) := by
  have hi := sub_nonneg.mpr (hw i)
  have he := pack779 (fun x => loss777 t x - loss777 t (x+(u i-l i))) (diff779 ht hi)
    (fun x hx => sub_nonneg.mpr (decreasing779 ht hx (add_nonneg hx hi) (le_add_of_nonneg_right hi)))
    (fun j => l j-u i) (fun j => u j-u i)
    (fun j => sub_le_sub_right (hw j) _) (fun j k hjk => sub_le_sub_right (ho j k hjk) _)
    S (b-u i) (sub_nonneg.mpr hb) (fun j hj => sub_le_sub_right (hs j hj) _)
  rw [show b-u i+(u i-l i) = b-l i by ring] at he
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) he
  rw [change778,show l j-u i+(u j-l j)=u j-u i by ring,
    show l j-u i+(u i-l i)+(u j-l j)=u j-u i+(u i-l i) by ring]
  ring

theorem rectangle780 (ht : 0 < t) (L R : Finset D) (a b : ℝ)
    (hab : a ≤ b) (hl : ∀ i ∈ L, u i ≤ a) (hr : ∀ j ∈ R, b ≤ l j) :
    (∑ i ∈ L, ∑ j ∈ R, change778 (loss777 t) (l j-u i) (u i-l i) (u j-l j)) ≤
      1 / (b-a+t) := by
  have he := pack779 (D:=Dᵒᵈ) (loss777 t) (decreasing779 ht)
    (fun _ hc => (bounds777 ht hc).1) (fun i => b-u i) (fun i => b-l i)
    (fun i => sub_le_sub_left (hw i) b) (fun i j h => sub_le_sub_left (ho j i h) b)
    L (b-a) (sub_nonneg.mpr hab) (fun i hi => sub_le_sub_left (hl i hi) b)
  exact (sum_le_sum fun i hi => strip780 l u hw ho ht i R b ((hl i hi).trans hab) hr).trans
    (he.trans (bounds777 ht (sub_nonneg.mpr hab)).2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.strip780
#print axioms Erdos366.Skeleton.Neutral.rectangle780
