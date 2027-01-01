import SK730End
import SK422End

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


open WindowPrice Sensor Profile Asymptotic Erdos366.Chain
open OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open OAI.NumberTheory.Beal.ProbeCalculus.World
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
    {I J D : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {P : Mux K A J D bs.length} {v : FinPlace K} {L : ScaledModel v 0}
    {S : P.Schedule v 0} {T : ℝ} (R : S.Run T L) [Fintype J] [Finite X] [Nonempty X]
    (G : ℝ) (E : D → Fin (bs.length+1) → ∀ m : L.I, P.Assign (R.b m) → L.B)
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

variable (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (hp : ∀ i k, (P.win k).cut.I ≤ (P.win i).cut.I)
    (he : ∀ᶠ m in L.u, ∀ i j x y, slot720 P (R.b m) j x = slot720 P (R.b m) j y →
      E i j m x = E i j m y)
    (hb : ∀ᶠ m in L.u, ∀ i j x, (L.lab m).av (E i j m x) ≤
      Real.exp (-((P.score S.h T 0 S.β i (j,none) + G)/L.b m)))

omit [Finite X] [Nonempty X] in
include hp he in
theorem typed731 (i : D) : ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (lifted729 R E i k) := by
  filter_upwards [L.eventually_fst.mpr he] with k hk x y h
  rw [lifted729,lifted729,R.typed_lifted i k h]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [hk i j x y (typed727 R j (hp i) k h)]

include hp he hs hb in
theorem budget731 [Profiles] [Bose] (hG : 0 < G)
    (ha : ∀ i (j : Fin (bs.length+1)), ∃ a : ℝ, 0 ≤ a ∧
      (∀ k, a ≤ P.level S.h T ⟨k,j,P.core k⟩) ∧
      (∀ k (d : Fin bs.length), j = d.castSucc → a ≤ S.raiseBy T (P.page k d)) ∧
      ∀ r : ℝ, 0 < r → listen a (rate728 S T G i j) (R.cap i (P.core i)) r = 0) :
    let Y := fun i (k : L.ι) x => L.red k (lifted729 R E i k x)
    (altered419 R Y R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  intro Y
  have hy (i) : ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I (Y i k) :=
    (typed731 R E hp he i).mono fun k h x y ht => congrArg (L.red k) (h ht)
  apply cost419 R Y hy
  intro W z hz i d
  rw [core664 P hs i d]
  let f : Fin (bs.length+1) → W.Val L.R := fun j k w =>
    L.red k (scl728 L (rate728 S T G i j) k.1) *
      L.red k (remainder729 R G E i j k.1 (z k w))
  have h : W.Has (L.view (focus P i (P.core i)) .id 0 (R.cap i (P.core i))) (∑ j, f j) := by
    refine has_sum fun j _ => ?_
    obtain ⟨a,h₀,hn,hh,hl⟩ := ha i j
    exact listen730 R G E i j (hp i) (he.mono fun _ h => h i j) hG h₀ hn hh hl W z hz
  refine h.congr ?_
  filter_upwards [residue729 R G E hG i (hb.mono fun _ h => h i)] with k hk
  funext w
  simp only [Pi.sub_apply,Y,(hk _).2,add_sub_cancel_left,Finset.sum_apply,f]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.typed731
#print axioms Erdos366.Skeleton.Neutral.budget731
