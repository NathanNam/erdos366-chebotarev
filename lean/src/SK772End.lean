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


open Finset
set_option maxHeartbeats 2300000
variable {D : Type} [Fintype D] [Nonempty D]

theorem fixed772 (S : Set (D → ℝ)) (hs : IsCompact S) (hn : S.Nonempty)
    (hp : ∀ x ∈ S, ∀ i, 0 < x i)
    (F : (D → ℝ) → D → ℝ) (hm : Set.MapsTo F S S)
    (hc : ∀ i, ContinuousOn (fun x => F x i) S)
    (hstrict : ∀ x ∈ S, ∀ y ∈ S, ∀ r : ℝ, 1 < r →
      (∀ i, x i ≤ r * y i) → (∀ i, y i ≤ r * x i) → ∀ i, F x i < r * F y i) :
    ∃ x ∈ S, F x = x := by
  let ratio (i : D) (x : D → ℝ) := max (F x i / x i) (x i / F x i)
  let dist (x : D → ℝ) := univ.sup' univ_nonempty (fun i => ratio i x)
  have hd : ContinuousOn dist S := by
    refine ContinuousOn.finset_sup'_apply (f:=ratio) univ_nonempty fun i _ => ?_
    have h : ContinuousOn (fun x : D → ℝ => x i) S := (continuous_apply _).continuousOn
    exact ((hc i).div h (fun x hx => (hp x hx i).ne')).sup
      (h.div (hc i) (fun x hx => (hp _ (hm hx) i).ne'))
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn hn hd
  refine ⟨x,hx,?_⟩
  have hy := hm hx
  have hbound (i : D) : F x i ≤ dist x * x i ∧ x i ≤ dist x * F x i := by
    have hr : ratio i x ≤ dist x := le_sup' (fun j => ratio j x) (mem_univ i)
    exact ⟨(div_le_iff₀ (hp x hx i)).mp ((le_max_left _ _).trans hr),
      (div_le_iff₀ (hp _ hy i)).mp ((le_max_right _ _).trans hr)⟩
  rcases le_or_gt (dist x) 1 with h|h
  · funext i
    have a := mul_le_mul_of_nonneg_right h (hp x hx i).le
    have b := mul_le_mul_of_nonneg_right h (hp _ hy i).le
    linarith only [a,b,(hbound i).1,(hbound i).2]
  exfalso
  refine (not_lt_of_ge (show dist x ≤ dist (F x) from hmin hy)) ?_
  refine (sup'_lt_iff univ_nonempty).mpr fun i _ => ?_
  have ha := fun j => (hbound j).1
  have hb := fun j => (hbound j).2
  exact max_lt ((div_lt_iff₀ (hp _ hy i)).mpr (hstrict _ hy _ hx _ h ha hb i))
    ((div_lt_iff₀ (hp _ (hm hy) i)).mpr (hstrict _ hx _ hy _ h hb ha i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed772
