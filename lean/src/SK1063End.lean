import SK1062End
import SK717End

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


open Real Finset Sensor Profile Erdos366.Chain
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Link I D)} {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
set_option maxHeartbeats 1100000
set_option maxRecDepth 33000

open Matrix MvPolynomial Gauss OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι}
    (Z : Gauss.Zoom S) (p : FinPlace K)
local notation "f₀" => S.arena.emb.comp ι
variable [Fintype I] {ρ : I → ℝ} {T : Matrix D D ℂ} {φ : K →+* ℂ} {a : ℝ}
    {ps : Program I D K}


theorem head1063 (u : ℝ) {G : ℝ} (hg : 2*(max 0 u+1) < G)
    (l w : Fin (bs.length+1) → D → ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l j.succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j)
    (B : Matrix D D K) (r : D → MvPolynomial I K)
    (hB : Erdos366.Head.ordered (l 0) B) (hr : ∀ i, constantCoeff (r i) = 0) :
    ∀ᶠ j in Z.U,
      let v := (S.lab (Z.cold p j)).av
      let z := data1056 hb Z w u j ∘ some
      let t := data1056 hb Z w u j none
      ∃ (T : Matrix D D S.B) (b : D → S.B), small701 v 1 T ∧ (∀ i, v (b i) ≤ 1) ∧
      ∀ (a d : ℕ → D → S.B) (s : D → S.B) (ps : Program I D K),
        line674 f₀ z t a d s ps e (B.map f₀) (eval₂ f₀ z ∘ r) =
          T *ᵥ (fun i => z (e i) * Erdos366.Chain.output f₀ z t a d s ps i) + b := by
  obtain ⟨hw',ho',_⟩ := separate1052 hb l w G hl hw ho
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr fun k =>
    scalar406 Z p (ι (B i k)) (δ:=1) one_pos
  have h₂ := eventually_all.mpr fun i => coeff694 Z p (r i) (δ:=1) one_pos
  filter_upwards [h₁,h₂] with j hF hR v z t
  let b := (Z.b j : ℝ)
  let c := max 0 u
  have hc : 0 ≤ c := le_max_left ..
  have hp : 0 < b := Z.b_pos_real j
  have hz (i : I) : v (z i) = exp (-(labeled1052 hb w i/b)) :=
    (S.generic_lab (Z.cold p j)).av_x (weight1056 hb Z w u j) (some i)
  have ht : v (1-t) ≤ exp (c/b) := by
    apply factor695 v t hp hc _ (S.lab (Z.cold p j)).ultra
    have ht' : v t = exp (-(-(u/b))) :=
      (S.generic_lab (Z.cold p j)).av_x (weight1056 hb Z w u j) none
    rw [ht',neg_neg,exp_le_exp]
    exact div_le_div_of_nonneg_right (le_max_right ..) hp.le
  let R := exp (-((G-(c+1))/b))
  have hR' : R ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (by change 2*(c+1) < G at hg; linarith) hp.le))
  obtain ⟨T,b₀,_,hT,hu,he⟩ := affine717 v (S.lab (Z.cold p j)).ultra f₀ hp
    (add_nonneg hc one_pos.le) hg (labeled1052 hb w) z hz t ht e (l 0) hw' ho' B r hB hr
    (fun i k => (hF i k).le) hR (base703 v (exp_pos _).le (-(l 0)))
  refine ⟨T,b₀,hT,fun i => (hu i).trans hR',?_⟩
  intro a d s ps
  rw [he,one_mulVec]
  exact congrArg (fun x => T *ᵥ x + b₀) (funext fun i => mulVec_diagonal _ _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.head1063
