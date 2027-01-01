import SK426End
import SK423End
import SK424End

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


open WindowPrice Sensor Profile Asymptotic
open OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open OAI.NumberTheory.Beal.ProbeCalculus.World
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : WindowPrice.Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : WindowPrice.Mux.Schedule P v κ} {T : ℝ}
  (R : S.Run T L) [Fintype J] [Fintype D] [Finite X] [Nonempty X]

set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

variable (τ : D → D)
  (U : D → Fin N → ∀ m : L.I, 𝓞 K → Seed (R.b m) → L.B)
  (f : D → ∀ m : L.I, P.Assign (R.b m) → L.B)

def feed427 (i : D) (j : Fin N) (m : L.I) (x : P.Assign (R.b m)) : L.B :=
  U i j m ((P.win (τ i)).x (x.1 (P.page (τ i) j))) (x.2 ⟨τ i,j.castSucc,P.core (τ i)⟩)

theorem use427
    (hw : ∀ i, (P.win (τ i)).cut.I ≤ (P.win i).cut.J)
    (hl : ∀ i (j : Fin N),
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤ S.raiseBy T (P.page (τ i) j) ∧
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤
        P.level S.h T ⟨τ i,j.castSucc,P.core (τ i)⟩) (i : D) (j : Fin N) :
    (∀ k : L.ι, (R.env k).Typed (P.core i).val (feed427 R τ U i j k.1)) ∧
    ∀ (W : World L.series) (z : W.Val R.Data), W.Sees R.base z →
      W.At (up (P.level S.h T ⟨i,j.succ,P.core i⟩))
        (fun k w => feed427 R τ U i j k.1 (z k w)) := by
  let s : P.Noise := ⟨τ i,j.castSucc,P.core (τ i)⟩
  let g := fun k : L.ι => U i j k.1
  have hu : s.2.2.val ≤ (P.win i).cut.J := (P.win (τ i)).cut.le.trans (hw i)
  exact ⟨typed423 R (τ i) j s (B:=fun _ => L.B) g (hw i) hu,
    fun W z hz => (available423 R (τ i) j s (B:=fun _ => L.B) g (hw i) hu
      (hl i j).1 (hl i j).2 W z hz).2⟩

theorem price427 [Profiles] [Bose] [Costs]
    (hw : ∀ i, (P.win (τ i)).cut.I ≤ (P.win i).cut.J)
    (hl : ∀ i (j : Fin N),
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤ S.raiseBy T (P.page (τ i) j) ∧
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤
        P.level S.h T ⟨τ i,j.castSucc,P.core (τ i)⟩)
    (he : ∀ i, ∀ᶠ m in L.u, ∀ x, f i m x = R.sensed i m x +
      ∑ j, R.z m i (j.succ,some (P.core i)) * L.emb (P.win i).d * feed427 R τ U i j m x)
    (hu : ∀ i, ∀ᶠ m in L.u, ∀ j x, (L.lab m).av (feed427 R τ U i j m x) < 1) :
    paid421 R f ≤ R.raw + (const L.u (S.error T false) + const L.u (S.error T true)) := by
  exact tariff426 R (fun i _ => P.core i) (feed427 R τ U) f he hu
    (fun i => .of_forall fun k j => (use427 R τ U hw hl i j).1 k)
    (fun W z hz i j => (use427 R τ U hw hl i j).2 W z hz)

omit [NumberField K] [Fintype J] [Finite X] [Nonempty X] in
theorem times427 (S : P.Schedule v κ)
    (hs : ∀ i, P.start i < P.start (τ i) + 1) :
    ∀ᶠ T in atTop, ∀ i (j : Fin N),
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤ S.raiseBy T (P.page (τ i) j) ∧
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤
        P.level S.h T ⟨τ i,j.castSucc,P.core (τ i)⟩ := by
  exact (taps424 S).mono fun _ h i j => h i (τ i) (hs i) j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feed427
#print axioms Erdos366.Skeleton.Neutral.use427
#print axioms Erdos366.Skeleton.Neutral.price427
#print axioms Erdos366.Skeleton.Neutral.times427
