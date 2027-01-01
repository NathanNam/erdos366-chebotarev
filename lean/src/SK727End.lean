import SK423End
import SK720End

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
    {P : Mux K A J D bs.length} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {S : P.Schedule v κ} {T : ℝ} (R : S.Run T L) [Fintype J]
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

theorem typed727 (j : Fin (bs.length+1)) {U : Sector}
    (hp : ∀ i, (P.win i).cut.I ≤ U) (k : L.ι) :
    (R.env k).Typed U (slot720 P (R.b k.1) j) := by
  intro x y h
  funext i
  apply Prod.ext
  · change P.carrier true i j x.1 = P.carrier true i j y.1
    cases j using Fin.lastCases with
    | last => simp [Mux.carrier]
    | cast d =>
      simp only [Mux.carrier,ite_true,Fin.lastCases_castSucc]
      exact ((P.win i).typed.mono (hp i)) (h.1 (P.page i d))
  · exact h.2 ⟨i,j,P.core i⟩ ((focus P i (P.core i)).le.trans (hp i))

variable [Finite X] [Nonempty X]

theorem sees727 (j : Fin (bs.length+1)) {a : ℝ}
    (hn : ∀ i, a ≤ P.level S.h T ⟨i,j,P.core i⟩)
    (hp : ∀ i (d : Fin bs.length), j = d.castSucc → a ≤ S.raiseBy T (P.page i d))
    (W : World L.series) (z : W.Val R.Data) (hz : W.Sees R.base z) :
    W.At (up a) (fun k w => slot720 P (R.b k.1) j (z k w)) := by
  refine (World.at_pi (W:=W) (a:=up a) (κ:=D)
    (X:=fun (_ : D) (k : L.ι) => 𝓞 K × Seed (R.b k.1))
    (x:=fun k w => slot720 P (R.b k.1) j (z k w))).mpr ?_
  intro i
  obtain ⟨hx,hy⟩ := sees_prod.mp hz
  have h₂ := (R.sees_noiseBase.mp hy ⟨i,j,P.core i⟩).zero
  rw [shift_at,sub_neg_eq_add,zero_add] at h₂
  have hu := h₂.cool (b:=up a) (by simp [hn i])
  have hc : W.At (up a) (fun k w => P.carrier true i j (z k w).1) := by
    cases j using Fin.lastCases with
    | last =>
      simp only [Mux.carrier,ite_true,Fin.lastCases_last]
      exact W.at_const _ (fun _ => (0 : 𝓞 K))
    | cast d =>
      simp only [Mux.carrier,ite_true,Fin.lastCases_castSucc]
      have h₁ := (R.sees_pageBase.mp hx (P.page i d)).assigns.zero
      rw [shift_at,sub_neg_eq_add,zero_add] at h₁
      exact (h₁.cool (b:=up a) (by simp [hp i d rfl])).map (fun _ x => (P.win i).x x)
  exact hc.pair hu

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.typed727
#print axioms Erdos366.Skeleton.Neutral.sees727
