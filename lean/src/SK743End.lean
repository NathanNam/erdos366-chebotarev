import SK742End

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


open Matrix Erdos366.Chain Erdos366.Noise WindowPrice
variable {I D : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (α : ℝ) {e : D → I}
    {p l : D → ℝ} (hp : ∀ i, 0 < p i)
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

include hp in
theorem tail743 :
    IsUnit (tail p).det ∧ (∀ t i, tail p t i ≠ 0 → l i ≤ l t) ∧
    ∀ i, 0 < (tail p i i).re ∧ ((tail p i i).re : ℂ) = tail p i i := by
  unfold tail
  refine ⟨?_,?_,?_⟩
  · rw [isUnit_iff_ne_zero,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp i)).ne'
  · intro t i ht
    by_cases he : t = i
    · exact le_of_eq (congrArg l he.symm)
    exact (ht (diagonal_apply_ne _ he)).elim
  intro i
  rw [diagonal_apply_eq,Complex.ofReal_re]
  exact ⟨Real.sqrt_pos.mpr (hp i),rfl⟩

include hp in
theorem plan743 (μ : ℕ → D → ℂ) (hN : bs.length = N)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hi : Function.Injective l)
    (hl : ∀ b ∈ bs, ∀ t i, b.L t i ≠ 0 → l i ≤ l t)
    (ho : ∀ b ∈ bs, ∀ i t, l i ≤ l t → b.l i ≤ b.l t)
    (hL : ∀ b ∈ bs, ∀ i, 0 < (b.L i i).re ∧ ((b.L i i).re : ℂ) = b.L i i)
    (hU : ∀ b ∈ bs, ∀ i, 0 < (b.U i i).re ∧ ((b.U i i).re : ℂ) = b.U i i) :
    ∃ W : Plan692 I D N, normalized692 P W α ∧ W.bs = bs ∧ W.e = e ∧ W.l = l ∧
      W.p = p ∧ W.μ = μ ∧
      (∀ i, W.ρ (e i) = center692 P α i + Real.log (inlet (tail p) bs i i).re) ∧
      ∀ (j : Fin bs.length) i, W.ρ ((bs.get j).e i) =
        Real.log ((bs.get j).U i i).re + Real.log (inlet (tail p) (bs.drop (j.val+1)) i i).re := by
  have ht := tail743 (l:=l) hp
  obtain ⟨ρ,ha,ho₀,hc,hx,hy⟩ := radius742 (center692 P α) hb ht.1 ht.2.1 hl ho ht.2.2 hL hU
  let W : Plan692 I D N := ⟨bs,hN,e,hb,ρ,p,μ,l,fun i => (hp i).le,ha,hi,ho₀⟩
  exact ⟨W,hc,rfl,rfl,rfl,rfl,rfl,hx,hy⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tail743
#print axioms Erdos366.Skeleton.Neutral.plan743
