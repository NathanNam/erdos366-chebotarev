import SK951End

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


open Finset Real
variable {N : ℕ}
local notation "J₀" => Fin (N+1)
set_option maxHeartbeats 6300000
set_option maxRecDepth 36000

def baseline952 (H : ℝ) (h d : J₀ → ℝ) (r : ℝ) :=
  max 0 (univ.sup' univ_nonempty (fun j => H - h j - ∑ i ∈ Iic j, d i/r))

def correction952 (l δ : J₀ → ℝ) (r : ℝ) :=
  ∑ i, if l i < r then δ i/r else 0

theorem compare952 (H r : ℝ) (l h d δ p q e : J₀ → ℝ) (hl : StrictMono l)
    (h₀ : p 0 ≤ H) (h₁ : ∀ k : Fin N, p k.succ ≤ q k.castSucc)
    {E : ℝ} (he : 0 ≤ E)
    (hlast : ∀ j, l j < r → (∀ k, l k < r → k ≤ j) → h j ≤ q j + E)
    (hs : ∀ k, max 0 (p k - q k - (d k+δ k)/r) ≤
      (if l k < r then p k - q k - (d k+δ k)/r else 0) + e k) :
    (∑ k, max 0 (p k - q k - (d k+δ k)/r)) - baseline952 H h d r +
      correction952 l δ r ≤ (∑ k, e k) + E := by
  let U := univ.filter (fun k => l k < r)
  have hh : (∑ k, max 0 (p k - q k - (d k+δ k)/r)) ≤
      ∑ k, ((if l k < r then p k - q k - (d k+δ k)/r else 0) + e k) :=
    sum_le_sum fun k _ => hs k
  rw [sum_add_distrib,← sum_filter] at hh
  unfold correction952
  rw [← sum_filter]
  have hb : 0 ≤ baseline952 H h d r := le_max_left ..
  by_cases hU : U.Nonempty
  · let j := U.max' hU
    have hj : l j < r := (mem_filter.mp (max'_mem U hU)).2
    have hm (k) (hk : l k < r) : k ≤ j := le_max' U k (mem_filter.mpr ⟨mem_univ _,hk⟩)
    have hu : univ.filter (fun k => l k < r) = Iic j := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_Iic]
      exact ⟨hm k,fun hk => (hl.monotone hk).trans_lt hj⟩
    have hh' : H - h j - (∑ i ∈ Iic j, d i/r) ≤ baseline952 H h d r :=
      le_max_of_le_right (le_sup' (fun j => H - h j - ∑ i ∈ Iic j, d i/r) (mem_univ j))
    rw [hu] at hh ⊢
    simp only [add_div,sum_sub_distrib,sum_add_distrib] at hh ⊢
    have hseg := segment951 p q h₁ j
    rw [sum_sub_distrib] at hseg
    linarith only [h₀,hseg,hlast j hj hm,hh',hh]
  have hu : univ.filter (fun k => l k < r) = ∅ := not_nonempty_iff_eq_empty.mp hU
  rw [hu,sum_empty] at hh ⊢
  linarith only [he,hb,hh]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.baseline952
#print axioms Erdos366.Skeleton.Neutral.correction952
#print axioms Erdos366.Skeleton.Neutral.compare952
