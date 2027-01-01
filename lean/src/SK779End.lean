import SK778End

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
set_option maxHeartbeats 2300000
variable {t a : ℝ}

theorem decreasing779 (ht : 0 < t) : AntitoneOn (loss777 t) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (f':=grad777 t)
    (continuous777 ht) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (first777 ht (Set.mem_Ioi.mp hx)).hasDerivWithinAt
  intro x hx
  rw [interior_Ici] at hx
  have h : 0 < x := hx
  have hl := log_le_sub_one_of_pos (div_pos h (add_pos h ht))
  rw [log_div h.ne' (add_pos h ht).ne'] at hl
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hl]) (sq_nonneg t)

theorem diff779 (ht : 0 < t) (ha : 0 ≤ a) :
    AntitoneOn (fun x => loss777 t x - loss777 t (x+a)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hm := positive778 ht (Set.mem_Ici.mp hx) ha (sub_nonneg.mpr hxy)
  rw [change778,show x + (y-x) = y by ring,show x+a+(y-x)=y+a by ring] at hm
  change loss777 t y - loss777 t (y+a) ≤ loss777 t x - loss777 t (x+a)
  linarith only [hm]

theorem pack779 {D : Type} [LinearOrder D] (f : ℝ → ℝ) (h : AntitoneOn f (Set.Ici 0))
    (hp : ∀ x, 0 ≤ x → 0 ≤ f x) (l u : D → ℝ) (hw : ∀ i, l i ≤ u i)
    (ho : ∀ i j, i < j → u i ≤ l j)
    (S : Finset D) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j ∈ S, c ≤ l j) :
    ∑ i ∈ S, (f (l i) - f (u i)) ≤ f c := by
  induction S using Finset.induction_on_min generalizing c with
  | empty => rw [sum_empty]; exact hp c hc
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi i h).false
    have h₀ := hs i (mem_insert_self _ _)
    have h₁ := hc.trans h₀
    rw [sum_insert hn]
    exact (add_le_add le_rfl (ih (u i) (h₁.trans (hw i))
      (fun j hj => ho i j (hi j hj)))).trans
        ((sub_add_cancel _ _).trans_le (h hc h₁ h₀))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.decreasing779
#print axioms Erdos366.Skeleton.Neutral.diff779
#print axioms Erdos366.Skeleton.Neutral.pack779
