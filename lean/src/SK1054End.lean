import SK1053End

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

omit [NumberField K] in
theorem length1054 (hp : Prepared ρ T φ a bs ps) : ps.length = bs.length := by
  simpa using congrArg List.length (prepared_edges ρ T hp)

theorem program1054 {c G : ℝ} (hc : 0 ≤ c) (hg : 2*(c+1) < G)
    (l w : Fin (bs.length+1) → D → ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l j.succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j)
    (hp : Prepared ρ T φ a bs ps) :
    let W := labeled1052 hb w
    ∀ᶠ j in Z.U, ∀ (z : I → S.B) (t : S.B),
      let v := (S.lab (Z.cold p j)).av
      let b := (Z.b j : ℝ)
      (∀ i, v (z i) = exp (-(W i/b))) → v t ≤ exp (c/b) →
      (∀ i, v (z (e i)) = exp (-(w 0 i/b))) ∧
      ∀ k : Fin bs.length,
        (∀ i r, v (mix1053 f₀ z t (length1054 hp) k i r) ≤
          exp (-(safe936 (w k.succ) (c+1) i r/b))) ∧
        (∀ i s, v (feeds1053 f₀ z t (length1054 hp) k i s) ≤ exp (-(G/2/b))) := by
  intro W
  obtain ⟨hw',_,ho'⟩ := separate1052 hb l w G hl hw ho
  filter_upwards [sample698 Z p (δ:=1) one_pos hp] with j hj z t v b hz ht
  have hs := hj c G hc (by linarith) W z t hz ht hw' ho'
  refine ⟨fun i => ?_, prices1053 f₀ z t hb w v (Z.b_pos_real j) ?_ hs⟩
  · rw [hz]
    unfold W
    rw [first1052]
  · exact fun k i => le_trans (by linarith only [hg]) (hw k i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.length1054
#print axioms Erdos366.Skeleton.Neutral.program1054
