import SK1054End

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

open Matrix MvPolynomial Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι}
    (Z : Gauss.Zoom S) (p : FinPlace K)
local notation "f₀" => S.arena.emb.comp ι
variable [Fintype I] {ρ : I → ℝ} {T : Matrix D D ℂ} {φ : K →+* ℂ} {a : ℝ}
    {ps : Program I D K}

variable {ν : Z.I → Type} [∀ j, Finite (ν j)]
    (slots : ∀ j, Option I → ν j) (prices : ∀ j, ν j → ℝ)

def draw1055 (j : Z.I) (i : Option I) := S.arena.x (prices j) (slots j i)

theorem cold1055 (u : ℝ) {G : ℝ} (hg : 2*(max 0 u+1) < G)
    (l w : Fin (bs.length+1) → D → ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l j.succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j)
    (hp : Prepared ρ T φ a bs ps)
    (hz : ∀ j i, prices j (slots j (some i)) = labeled1052 hb w i / Z.b j)
    (hd : ∀ j, prices j (slots j none) = -(u / Z.b j)) :
    let x := draw1055 Z slots prices
    ∀ᶠ j in Z.U,
      let v := (S.lab (Z.cold p j)).av
      let b := (Z.b j : ℝ)
      let z := x j ∘ some
      let t := x j none
      (∀ i, v (z (e i)) = exp (-(w 0 i/b))) ∧
      ∀ k : Fin bs.length,
        (∀ i r, v (mix1053 f₀ z t (length1054 hp) k i r) ≤
          exp (-(safe936 (w k.succ) (max 0 u+1) i r/b))) ∧
        ∀ i s, v (feeds1053 f₀ z t (length1054 hp) k i s) ≤ exp (-(G/2/b)) := by
  intro x
  filter_upwards [program1054 hb Z p (le_max_left 0 u) hg l w hl hw ho hp] with j hj
  have h (i : Option I) : (S.lab (Z.cold p j)).av (x j i) = exp (-(prices j (slots j i))) :=
    (S.generic_lab (Z.cold p j)).av_x (prices j) (slots j i)
  refine hj (x j ∘ some) (x j none) (fun i => ?_) ?_
  · rw [Function.comp_apply,h,hz]
  · rw [h,hd,neg_neg,Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (le_max_right ..) (Z.b_pos_real j).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.draw1055
#print axioms Erdos366.Skeleton.Neutral.cold1055
