import SK184Sim
import SK184Rows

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


open Real Filter
variable {ok : Nat.Primes → Prop} {ι : Type} [Fintype ι] {N : ι → ℕ}

/-- Each label may use its own interval, of any prescribed finite length
and arbitrarily far out. The simultaneous translation is relative to
those different starting points. -/
theorem dense276 (hs : supply184 ok) (R : ℝ)
    (f : ∀ i, Fin (N i) → ℝ) (A : ι → ℝ → Prop)
    (h : ∀ i, ∀ B T : ℝ, ∃ t ≥ B, ∀ x ∈ Set.Icc 0 T, ∃ k, A i (t+x+f i k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, ok p ∧ R ≤ log p.val ∧
      ∀ i, ∀ B y : ℝ, ∃ t ≥ B, A i t ∧ close184 ε (log p.val) t y := by
  let J := ∀ i, Fin (N i)
  let e := Fintype.equivFin J
  obtain ⟨P,hP,T,_,hc⟩ := crt184 hs R (Fintype.card J) hε
  by_contra! hbad
  choose i B y hy using (fun j => hbad (P j) (hP j).1 (hP j).2)
  let u := fun j => f (i j) (e.symm j (i j))
  have ht : ∀ᶠ t in atTop, ∀ j, B j ≤ t + u j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (B j - u j)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨b,hb⟩ := eventually_atTop.mp ht
  choose t ht hw using fun a => h a b T
  obtain ⟨x,hx,hxy⟩ := hc (fun j => y j - u j - t (i j))
  choose w hw' using fun a => hw a x hx
  let j := e w
  have ha : A (i j) (t (i j)+x+u j) := by
    have hj : e.symm j = w := e.symm_apply_apply _
    unfold u
    rw [hj]
    exact hw' _
  apply hy j _ (hb _ ((ht (i j)).trans (le_add_of_nonneg_right hx.1)) j) ha
  obtain ⟨k,hk⟩ := hxy j
  exact ⟨k, by rw [show t (i j)+x+u j-y j = x - (y j - u j - t (i j)) by ring]; exact hk⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dense276
