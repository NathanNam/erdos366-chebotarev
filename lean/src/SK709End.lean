import SK708End
import SK698End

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


open Matrix Erdos366.Chain MvPolynomial
variable {I D L R : Type} [Field L] [CommRing R] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) {b c g : ℝ} (hb : 0 < b) (hu : IsNonarchimedean v)
    (hc : 0 ≤ c) (hg : 2*c < g)
    (l : D → ℝ) (hi : Function.Injective l)
    (w : I → ℝ) (f : R →+* L) (z : I → L) (t : L)
    {bs : List (Link I D)} {ps : Program I D R}
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
local notation "r₀" => Real.exp (-((g-c)/b))

def part709 (ps : Program I D R) {m : ℕ} (hl : ps.length = m) (j : Fin m) :=
  ps.get ⟨j.val,by rw [hl]; exact j.isLt⟩

def feed709 (T : Matrix D D (MvPolynomial I R)) : Matrix D D L :=
  (1-t) • T.map (eval₂ f z)

include hb hu hc hg hi in
theorem program709 (h : List.Forall₂ (step698 v f b c w z t) bs ps)
    (hw : ∀ a, g ≤ w a)
    (ho : ∀ (j : Fin bs.length) i k, l i < l k →
      w ((bs.get j).e i) + g ≤ w ((bs.get j).e k)) :
    ∃ (A : Matrix D D L) (W : Fin (bs.length+1) → Matrix D D L)
        (q : Fin bs.length → D → L),
      pair703 v r₀ (-l) A (W 0) ∧ (∀ j, small701 v r₀ (W j - 1)) ∧
      ∀ j : Fin bs.length,
        let u := part709 ps h.length_eq.symm j
        u.1 = (bs.get j).e ∧
        (∀ i, v (q j i) = Real.exp (-(w ((bs.get j).e i)/b))) ∧
        W j.castSucc * pass695 f z t u.1 u.2 = diagonal (q j) * W j.succ ∧
        small701 v r₀ (feed709 f z t u.2.P) ∧ small701 v r₀ (feed709 f z t u.2.Q) := by
  let u := part709 ps h.length_eq.symm
  let M := fun j => pass695 f z t (u j).1 (u j).2
  have hs (j : Fin bs.length) : step698 v f b c w z t (bs.get j) (u j) :=
    h.get j.isLt (by rw [← h.length_eq]; exact j.isLt)
  have hm (j : Fin bs.length) : scores700 v b c (w ∘ (bs.get j).e) (M j) :=
    ⟨(hs j).2.1,fun i k => ((hs j).2.2 i k).1⟩
  obtain ⟨A,B,q,hA,hq,hh⟩ :=
    sweep708 v hb hu hc hg l hi (fun j => w ∘ (bs.get j).e) M ho hm
  have hr : 0 ≤ r₀ := (Real.exp_pos _).le
  obtain ⟨W,he,hW,ht⟩ := hh 1 1 (base703 v hr l)
  rw [one_mul] at he
  refine ⟨A,W,q,he.symm ▸ hA,hW,?_⟩
  intro j
  have ha (i : D) : Real.exp (-((w ((bs.get j).e i)-c)/b)) ≤ r₀ :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (sub_le_sub_right (hw _) c) hb.le))
  exact ⟨(hs j).1,hq j,ht j,fun i k => ((hs j).2.2 i k).2.1.trans (ha i),
    fun i k => ((hs j).2.2 i k).2.2.trans (ha i)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.part709
#print axioms Erdos366.Skeleton.Neutral.feed709
#print axioms Erdos366.Skeleton.Neutral.program709
