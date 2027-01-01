import SK741End
import SK740End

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


open Matrix Erdos366.Chain Erdos366.Noise
variable {I D : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {ρ : I → ℝ} {T : Matrix D D ℂ} {l : D → ℝ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

theorem align742 (hT : IsUnit T.det)
    (ht : ∀ t i, T t i ≠ 0 → l i ≤ l t)
    (hl : ∀ b ∈ bs, ∀ t i, b.L t i ≠ 0 → l i ≤ l t)
    (ho : ∀ b ∈ bs, ∀ i t, l i ≤ l t → b.l i ≤ b.l t)
    (hr : ∀ (j : Fin bs.length) i,
      (Real.exp (ρ ((bs.get j).e i)) : ℂ) =
        (bs.get j).U i i * inlet T (bs.drop (j.val+1)) i i) :
    (∀ t i, inlet T bs t i ≠ 0 → l i ≤ l t) ∧ Aligned ρ T bs := by
  induction bs with
  | nil => exact ⟨ht,hT⟩
  | cons a bs ih =>
    have h := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      (fun b hb => ho b (List.mem_cons_of_mem a hb))
      (fun j i => hr j.succ i)
    rw [Aligned]
    exact ⟨hl a List.mem_cons_self,fun t i hn => ho a List.mem_cons_self i t (h.1 t i hn),
      hr 0,h.2⟩

theorem radius742 (C : D → ℝ) {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hT : IsUnit T.det) (ht : ∀ t i, T t i ≠ 0 → l i ≤ l t)
    (hl : ∀ b ∈ bs, ∀ t i, b.L t i ≠ 0 → l i ≤ l t)
    (ho : ∀ b ∈ bs, ∀ i t, l i ≤ l t → b.l i ≤ b.l t)
    (h₀ : ∀ i, 0 < (T i i).re ∧ ((T i i).re : ℂ) = T i i)
    (hL : ∀ b ∈ bs, ∀ i, 0 < (b.L i i).re ∧ ((b.L i i).re : ℂ) = b.L i i)
    (hU : ∀ b ∈ bs, ∀ i, 0 < (b.U i i).re ∧ ((b.U i i).re : ℂ) = b.U i i) :
    ∃ ρ : I → ℝ, Aligned ρ T bs ∧ (∀ t i, inlet T bs t i ≠ 0 → l i ≤ l t) ∧
      (∀ i, (Real.exp (ρ (e i)) : ℂ) = (Real.exp (C i) : ℂ) * inlet T bs i i) ∧
      (∀ i, ρ (e i) = C i + Real.log (inlet T bs i i).re) ∧
      ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) =
        Real.log ((bs.get j).U i i).re + Real.log (inlet T (bs.drop (j.val+1)) i i).re := by
  let x := fun i => C i + Real.log (inlet T bs i i).re
  let y := fun (j : Fin bs.length) i =>
    Real.log ((bs.get j).U i i).re + Real.log (inlet T (bs.drop (j.val+1)) i i).re
  let r := assemble662 hb x y
  have hx (i : D) : r (e i) = x i := label662 hb x y (.inl i)
  have hy (j : Fin bs.length) (i : D) : r ((bs.get j).e i) = y j i :=
    label662 hb x y (.inr (j,i))
  have h (n : ℕ) (i : D) :
      (Real.exp (Real.log (inlet T (bs.drop n) i i).re) : ℂ) = inlet T (bs.drop n) i i := by
    cases hh : bs.drop n with
    | nil =>
      rw [inlet,Real.exp_log (h₀ i).1,(h₀ i).2]
    | cons a as₀ =>
      have hmem : a ∈ bs.drop n := by rw [hh]; exact List.mem_cons_self
      have ha : a ∈ bs := List.mem_of_mem_drop hmem
      rw [inlet,Real.exp_log (hL a ha i).1,(hL a ha i).2]
  have hr (j : Fin bs.length) (i : D) : (Real.exp (r ((bs.get j).e i)) : ℂ) =
      (bs.get j).U i i * inlet T (bs.drop (j.val+1)) i i := by
    have hu := hU (bs.get j) (List.get_mem ..) i
    rw [hy]
    unfold y
    rw [Real.exp_add,Complex.ofReal_mul,Real.exp_log hu.1,hu.2,h]
  have ha := align742 hT ht hl ho hr
  refine ⟨r,ha.2,ha.1,?_,hx,hy⟩
  intro i
  rw [hx]
  unfold x
  rw [Real.exp_add,Complex.ofReal_mul]
  have ht₀ := h 0 i
  rw [List.drop_zero] at ht₀
  rw [ht₀]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.align742
#print axioms Erdos366.Skeleton.Neutral.radius742
