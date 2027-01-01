import SK714End
import SK715End
import SK703End
import SK674End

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
variable {R I D L : Type} [CommRing R] [Field L] [DecidableEq D] [Fintype D]
    (v : AbsoluteValue L ℝ) (hu : IsNonarchimedean v) (f : R →+* L)
    {b g c δ : ℝ} (hb : 0 < b) (hc : 0 ≤ c+δ) (hg : 2*(c+δ) < g)
    (w : I → ℝ) (z : I → L) (hz : ∀ i, v (z i) = Real.exp (-(w i / b)))
    (t : L) (ht : v (1-t) ≤ Real.exp (c/b)) (e : D → I) (l : D → ℝ)
    (hw : ∀ i, g ≤ w i) (ho : ∀ i k, l i < l k → w (e i) + g ≤ w (e k))
set_option maxHeartbeats 8600000
set_option maxRecDepth 18000
local notation "r₀" => Real.exp (-((g-(c+δ))/b))

include hu hb hc hg hz ht hw ho in
theorem affine717 (B : Matrix D D R) (r : D → MvPolynomial I R)
    (hB : Erdos366.Head.ordered l B)
    (hr : ∀ i, constantCoeff (r i) = 0)
    (h₁ : ∀ i k, v (f (B i k)) ≤ Real.exp (δ/b))
    (h₂ : ∀ i, finite695 v f (r i) b δ) {U W : Matrix D D L}
    (hU : pair703 v r₀ (-l) U W) :
    ∃ (T : Matrix D D L) (u : D → L),
      tri701 v r₀ (-l) T ∧ small701 v 1 T ∧ (∀ i, v (u i) ≤ r₀) ∧
      ∀ (a d : ℕ → D → L) (s : D → L) (ps : Program I D R),
        line674 f z t a d s ps e (B.map f) (eval₂ f z ∘ r) =
          T *ᵥ (diagonal (z ∘ e) *ᵥ (W *ᵥ Erdos366.Chain.output f z t a d s ps)) + u := by
  have hg' : 0 ≤ g := by linarith
  have hr₀ : 0 ≤ r₀ := (Real.exp_pos _).le
  have hr₁ : r₀ ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (by linarith) hb.le))
  let M := (1 : Matrix D D L) + (1-t) • B.map f
  have hM := head714 v hb l (w ∘ e) (z ∘ e) (fun i => hz (e i)) ho
    (inlet715 v f t ht l B hB h₁)
  have ha : tri701 v (Real.exp ((c+δ)/b)) (-l) U :=
    ⟨fun i j => ((hU.pos.1 i j).trans hr₁).trans
      (Real.one_le_exp_iff.mpr (div_nonneg hc hb.le)),hU.pos.2⟩
  have ht' := head714 v hb l (w ∘ e) (z ∘ e) (fun i => hz (e i)) ho ha
  have hT := triMul701 v hr₀ hr₁ (-l) hu hM ht'
  refine ⟨_,(1-t) • (eval₂ f z ∘ r),hT,?_,?_,?_⟩
  · intro i j
    by_cases he : i = j
    · subst j; rw [diag701 v (-l) hT,map_one]
    exact (entry701 v (-l) hT he).1.trans hr₁
  · exact fun i => offset715 v hu f hb w z hz t ht hg' hw (r i) (hr i) (h₂ i)
  intro a d s ps
  rw [restore714 v (w ∘ e) (z ∘ e) (fun i => hz (e i)) M U W hU.mul]
  funext i
  simp only [line674,M,add_mulVec,one_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,mulVec_diagonal,Function.comp_apply]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.affine717
