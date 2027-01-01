import SK427End
import SK428End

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


set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

open WindowPrice.Mux


variable (S : P.Schedule v κ) [Fintype J] [Fintype D]

variable (τ : D → D) [Finite X] [Nonempty X]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

def entry429 (L : ScaledModel v κ) (U : D → Fin N → ∀ m : L.I, 𝓞 K → Seed (L.b m) → L.B)
    (i : D) (j : Fin N) (m : L.I) (x : P.Assign (L.b m)) : L.B :=
  U i j m ((P.win (τ i)).x (x.1 (P.page (τ i) j))) (x.2 ⟨τ i,j.castSucc,P.core (τ i)⟩)

def value429 (T : ℝ) (L : ScaledModel v κ) (e : K →+* F)
    (f : D → ∀ m : L.I, P.Assign (L.b m) → L.B) : Asymptotic L.u :=
  mk L.u fun m =>
    let r := P.rig e S.h T true (L.b m)
    (Body.view (L.lab m).toPriceAt.lab r.tap +
      ∑ i, (Leg.power (L.lab m).toPriceAt.lab (f i m)).atSite (up (height S.h T))).cost r.env

theorem estimate429 [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (τ i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (τ i) + 1) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (e : K →+* F) (σ : F →+* L.B), σ.comp e = L.emb →
    ∀ (z : L.I → ∀ i, P.Term i → L.B)
    (U : D → Fin N → ∀ m : L.I, 𝓞 K → Seed (L.b m) → L.B)
    (f : D → ∀ m : L.I, P.Assign (L.b m) → L.B),
      (∀ᶠ m in L.u, ∀ i t, (L.lab m).av (z m i t) =
          Real.exp (-(P.score S.h T S.δ S.β i t / L.b m))) →
      (∀ i, ∀ᶠ m in L.u, ∀ x, f i m x = (P.rig e S.h T true (L.b m)).signal σ (z m) i x +
        ∑ j, z m i (j.succ,some (P.core i)) * L.emb (P.win i).d * entry429 (P:=P) τ L U i j m x) →
      (∀ i, ∀ᶠ m in L.u, ∀ j x, (L.lab m).av (entry429 (P:=P) τ L U i j m x) < 1) →
      value429 S T L e f - P.baseline S.h T L L.b ≤
        const L.u (P.cost L S.δ - P.correction v κ S.β + ε) := by
  filter_upwards [bound428 S hε,times427 τ S hs] with T ht hl
  intro L e σ hσ z U f hz he hu
  let G (m : L.I) := ∀ i t, (L.lab m).av (z m i t) =
    Real.exp (-(P.score S.h T S.δ S.β i t / L.b m))
  let w : L.I → ∀ i, P.Term i → L.B := fun m i t =>
    if G m then z m i t else (L.lab m).lab.scl (P.score S.h T S.δ S.β i t / L.b m)
  have hwz : ∀ᶠ m in L.u, w m = z m := hz.mono fun m hm =>
    funext fun i => funext fun t => ite_eq_left (show G m from hm)
  have hav : ∀ m i t, (L.lab m).av (w m i t) =
      Real.exp (-(P.score S.h T S.δ S.β i t / L.b m)) := by
    intro m i t
    dsimp only [w]
    split
    · exact ‹G m› i t
    · exact (L.lab m).lab.av_scl _
  let R : S.Run T L :=
    { ok := ht.1, live := true, b := L.b, scale := ⟨1,one_pos,fun _ => (one_mul _).symm⟩,
      F := F, e := e, σ := σ, emb := hσ, z := w, av := hav }
  apply ht.2 L R (value429 S T L e f)
  refine price427 R τ U f hw hl ?_ hu
  intro i
  filter_upwards [hwz, he i] with m hm hi x
  change f i m x = (P.rig e S.h T true (L.b m)).signal σ (w m) i x +
    ∑ j, w m i (j.succ,some (P.core i)) * L.emb (P.win i).d * entry429 (P:=P) τ L U i j m x
  rw [hm]
  exact hi x

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entry429
#print axioms Erdos366.Skeleton.Neutral.value429
#print axioms Erdos366.Skeleton.Neutral.estimate429
