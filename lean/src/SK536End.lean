import SK435End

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
  {J I : Type} {N : ℕ} {P : WindowPrice.Mux K A J (Fin 2 × I) N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : WindowPrice.Mux.Schedule P v κ} {T : ℝ}


set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

open WindowPrice.Mux


variable (S : P.Schedule v κ) [Fintype J] [Fintype I]

variable [Finite X] [Nonempty X]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

def partner536 (i : Fin 2 × I) : Fin 2 × I := (partner431 i.1,i.2)

def slot536 (P : Mux K A J (Fin 2 × I) N) (b : ℝ) (i : Fin 2 × I) (j : Fin N)
    (x : P.Assign b) := ((P.win i).x (x.1 (P.page i j)),x.2 ⟨i,j.castSucc,P.core i⟩)

theorem sample536 [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner536 i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner536 i) + 1)
    (hd : ∀ i, (P.win i).d = 1) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (e : K →+* F) (σ : F →+* L.B), σ.comp e = L.emb →
    ∀ (f : Fin 2 × I → ∀ m : L.I, P.Assign (L.b m) → L.B),
      (∀ᶠ m in L.u, ∃ (y : ∀ i, P.Term i → L.B)
        (U : Fin 2 × I → Fin N → 𝓞 K → Seed (L.b m) → L.B),
      (∀ i t, (L.lab m).av (y i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b m))) ∧
      ∀ i, (∀ x, f i m x =
        (P.rig e S.h T true (L.b m)).signal σ y i x +
        ∑ j, y i (j.succ,some (P.core i)) *
          U i j (slot536 P (L.b m) (partner536 i) j x).1
            (slot536 P (L.b m) (partner536 i) j x).2) ∧
      ∀ j x, (L.lab m).av (U i j (slot536 P (L.b m) (partner536 i) j x).1
        (slot536 P (L.b m) (partner536 i) j x).2) < 1) →
      value429 S T L e f - P.baseline S.h T L L.b ≤
        const L.u (P.cost L S.δ - P.correction v κ S.β + ε) := by
  filter_upwards [estimate429 (F:=F) S partner536 hε hw hs] with T ht
  intro L e σ hσ f hh
  let Q := fun (m : L.I) (y : ∀ i, P.Term i → L.B)
      (U : Fin 2 × I → Fin N → 𝓞 K → Seed (L.b m) → L.B) =>
      (∀ i t, (L.lab m).av (y i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b m))) ∧
      ∀ i, (∀ x, f i m x =
        (P.rig e S.h T true (L.b m)).signal σ y i x +
        ∑ j, y i (j.succ,some (P.core i)) *
          U i j (slot536 P (L.b m) (partner536 i) j x).1
            (slot536 P (L.b m) (partner536 i) j x).2) ∧
      ∀ j x, (L.lab m).av (U i j (slot536 P (L.b m) (partner536 i) j x).1
        (slot536 P (L.b m) (partner536 i) j x).2) < 1
  have ha (m : L.I) : ∃ y U, (∃ y U, Q m y U) → Q m y U := by
    by_cases h : ∃ y U, Q m y U
    · obtain ⟨y,U,hy⟩ := h
      exact ⟨y,U,fun _ => hy⟩
    · exact ⟨0,0,fun he => (h he).elim⟩
  choose y U h using ha
  refine ht L e σ hσ y (fun i j m => U m i j) f (hh.mono fun m hm => (h m hm).1) ?_ ?_
  · intro i
    filter_upwards [hh] with m hm x
    have he : L.emb ((P.win i).d : K) = 1 := by rw [hd]; exact map_one L.emb
    simp only [he,mul_one]
    exact ((h m hm).2 i).1 x
  · exact fun i => hh.mono fun m hm => ((h m hm).2 i).2


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.partner536
#print axioms Erdos366.Skeleton.Neutral.slot536
#print axioms Erdos366.Skeleton.Neutral.sample536
