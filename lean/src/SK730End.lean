import SK727End
import SK729End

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

variable (i : D) (j : Fin (bs.length+1))
  (hp : ∀ k, (P.win k).cut.I ≤ (P.win i).cut.I)
  (he : ∀ᶠ m in L.u, ∀ x y, slot720 P (R.b m) j x = slot720 P (R.b m) j y →
    E i j m x = E i j m y)

include hp he in
theorem listen730 [Profiles] (hG : 0 < G)
    {a : ℝ} (ha : 0 ≤ a)
    (hn : ∀ k, a ≤ P.level S.h T ⟨k,j,P.core k⟩)
    (hh : ∀ k (d : Fin bs.length), j = d.castSucc → a ≤ S.raiseBy T (P.page k d))
    (hl : ∀ r : ℝ, 0 < r → listen a (rate728 S T G i j) (R.cap i (P.core i)) r = 0)
    (W : World L.series) (z : W.Val R.Data) (hz : W.Sees R.base z) :
    W.Has (L.view (focus P i (P.core i)) .id 0 (R.cap i (P.core i)))
      (fun k w => L.red k (scl728 L (rate728 S T G i j) k.1) *
        L.red k (remainder729 R G E i j k.1 (z k w))) := by
  have htyped : ∀ᶠ k in L.U, (R.env k).Typed (P.win i).cut.I
      (fun x => L.red k (remainder729 R G E i j k.1 x)) := by
    filter_upwards [L.eventually_fst.mpr he] with k hk x y h
    exact congrArg (fun a => L.red k (a / R.gauge i k.1 / scl728 L (rate728 S T G i j) k.1))
      (hk x y (typed727 R j hp k h))
  have hu := hz.assigns.typed htyped
  have ht : W.At (up a)
      (fun k w => L.red k (remainder729 R G E i j k.1 (z k w))) := by
    apply (sees727 R j hn hh W z hz).of_factors
    filter_upwards [L.eventually_fst.mpr he] with k hk x y h
    exact congrArg (fun a => L.red k (a / R.gauge i k.1 / scl728 L (rate728 S T G i j) k.1))
      (hk _ _ h)
  exact has_mul_auto (R.radial_cap _ _) ha
    (val728 L (positive728 hG i j R.ok)) hu ht hl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listen730
