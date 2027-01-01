import AO76Pair
import AO76Recover

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {V : Type} [Fintype V] [AddCommGroup V]
    {d : ℝ} {I J K : Sector}

def total (w : V × V) := w.1 + w.2

def seed (L : PriceModel) (V : Type) [Fintype V] [AddCommGroup V] (d : ℝ) : Body L (V × V) :=
  pair L V 0 0 + tap L (up d) total

theorem total_type (h : I.Bisect J K) : (world J K V).Typed I total := by
  intro x y hxy
  exact congrArg₂ (· + ·) (hxy.1 h.left_le) (hxy.2 h.right_le)

theorem seed_sep (L : PriceModel) (V : Type) [Fintype V] [AddCommGroup V] (d : ℝ) :
    (seed L V d).Sep := (pair_sep L V 0 0).add_right _

/-- Reverse inequality at port zero. Compare two independent tilted readings
to the sum at d, then let the two wrong-side errors go to zero. -/
theorem seed_lower (L : PriceModel) (V : Type) [Fintype V] [AddCommGroup V]
    (h : I.Bisect J K) (hd : 0 ≤ d) :
    price I d (Real.log (Fintype.card V)) ≤ (seed L V d).cost (world J K V) := by
  apply le_of_forall_pos_le_add
  intro ε he
  have hs := seed_sep L V d
  have hw : Holds (seed L V d) (tap L (up d) total) := holds_tap.left _
  have hy : Holds (seed L V d) (tap L 0 Prod.fst) := (holds_tap.right _).right _
  have hz : Holds (seed L V d) (tap L 0 Prod.snd) := (holds_tap.left _).right _
  obtain ⟨p,hp⟩ := recover (L := L) (A := world J K V) (x := total)
    (y := Prod.fst) (z := Prod.snd) h hd (half_pos he)
  obtain ⟨q,hq⟩ := recover (L := L) (A := world J K V) (x := total)
    (y := Prod.snd) (z := Prod.fst) h.symm hd (half_pos he)
  have ht : (world J K V).Typed I total := total_type h
  have h₁ := hp _ hs ht (right_type J K) hw hz (by intro a; simp [total])
  have h₂ := hq _ (hs.add_right (tap L p Prod.fst)) ht (left_type J K)
    (hw.right _) (hy.right _) (by intro a; simp [total])
  have hm : pair L V p q ≤ seed L V d + tap L p Prod.fst + tap L q Prod.snd := by
    unfold pair
    rw [add_assoc]
    exact le_add_of_nonneg_left (Body.nonneg _)
  have h₃ := cost_mono (world J K V) (pair_sep L V p q) ((hs.add_right _).add_right _) hm
  rw [pair_cost] at h₃
  rw [price_split h]
  linarith only [h₁,h₂,h₃]

end
end Erdos366.Splice
