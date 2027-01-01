import SK572End
import SK538End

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


section sampling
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

variable [Finite X] [Nonempty X]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]



def slot574 (P : Mux K A J D N) (b : ℝ) (i : D) (j : Fin N)
    (x : P.Assign b) := ((P.win i).x (x.1 (P.page i j)),x.2 ⟨i,j.castSucc,P.core i⟩)

theorem sample574 (π : D → D) [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (π i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (π i) + 1)
    (hd : ∀ i, (P.win i).d = 1) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (e : K →+* F) (σ : F →+* L.B), σ.comp e = L.emb →
    ∀ (f : D → ∀ m : L.I, P.Assign (L.b m) → L.B),
      (∀ᶠ m in L.u, ∃ (y : ∀ i, P.Term i → L.B)
        (U : D → Fin N → 𝓞 K → Seed (L.b m) → L.B),
      (∀ i t, (L.lab m).av (y i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b m))) ∧
      ∀ i, (∀ x, f i m x =
        (P.rig e S.h T true (L.b m)).signal σ y i x +
        ∑ j, y i (j.succ,some (P.core i)) *
          U i j (slot574 P (L.b m) (π i) j x).1
            (slot574 P (L.b m) (π i) j x).2) ∧
      ∀ j x, (L.lab m).av (U i j (slot574 P (L.b m) (π i) j x).1
        (slot574 P (L.b m) (π i) j x).2) < 1) →
      value429 S T L e f - P.baseline S.h T L L.b ≤
        const L.u (P.cost L S.δ - P.correction v κ S.β + ε) := by
  filter_upwards [estimate429 (F:=F) S π hε hw hs] with T ht
  intro L e σ hσ f hh
  let Q := fun (m : L.I) (y : ∀ i, P.Term i → L.B)
      (U : D → Fin N → 𝓞 K → Seed (L.b m) → L.B) =>
      (∀ i t, (L.lab m).av (y i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b m))) ∧
      ∀ i, (∀ x, f i m x =
        (P.rig e S.h T true (L.b m)).signal σ y i x +
        ∑ j, y i (j.succ,some (P.core i)) *
          U i j (slot574 P (L.b m) (π i) j x).1
            (slot574 P (L.b m) (π i) j x).2) ∧
      ∀ j x, (L.lab m).av (U i j (slot574 P (L.b m) (π i) j x).1
        (slot574 P (L.b m) (π i) j x).2) < 1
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

end sampling

open Erdos366.Prices.Cut PowerPrice WindowPrice Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D I : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (e : (Fin 2 × I) ≃ D)
set_option maxHeartbeats 4400000
set_option maxRecDepth 17000
local notation "L₀" => shuffle565 P e
local notation "ν₀[" b "]" => Var (P.Assign b) P.Term
local notation "ν₁[" b "]" => Var (Mux.Assign L₀ b) (Mux.Term L₀)


local notation "p₀[" b "]" => rename565 P e b

local notation "A₁[" k "]" => sub521 L₀ k
variable [Fintype D] [Fintype I] [Fintype X] [Fintype J] {F : Type}
    [Field F] [CharZero F] [IsAlgClosed F] (ι : K →+* F)
    (κ M : ℝ) (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)


def partner574 (e : (Fin 2 × I) ≃ D) (i : D) := e (partner536 (e.symm i))

def beta574 (e : (Fin 2 × I) ≃ D) (κ : ℝ) (C : Fin 2 × I → ℝ)
    (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ) (i : D) :=
  beta538 κ C R T (e.symm i)

local notation "β₀" => beta574 e κ C R T

theorem solve574 {B : Type} [Field B] :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α η : ℝ,
    ∀ (v : AbsoluteValue B ℝ), IsNonarchimedean v → ∀ (σ : F →+* B)
    (z : Option (Var (P.Assign b) P.Term) → B),
    (∀ o, v (z o) = Real.exp (-grid571 P e b C R T κ M H α η o)) →
    ∀ (n : ℕ) (d : I → F) (V : ∀ k, Mux.Assign A₁[k] b → Data382 (aux342 A₁[k] b F) N),
    (∀ k, (∀ x, fixed417 A₁[k] b (d k) (V k x)) ∧ (∃ x, shared431 A₁[k] b (V k) x) ∧
      local431 A₁[k] b (V k)) →
    (∀ k, v (σ (d k)) ≤ Real.exp (1/b)) →
    ∃ (y : ∀ i, P.Term i → B) (U : D → Fin N → 𝓞 K → Seed b → B),
      (∀ i t, v (y i t) = Real.exp (-(P.score 1 H 0 β₀ i t / b))) ∧
      ∀ i, (∀ x, ev331 (noise298 P b) σ z (line572 P e ι b H n V i x) =
        (P.rig ι 1 H true b).signal σ y i x +
        ∑ j, y i (j.succ,some (P.core i)) *
          U i j (slot574 P b (partner574 e i) j x).1 (slot574 P b (partner574 e i) j x).2) ∧
      ∀ j x, v (U i j (slot574 P b (partner574 e i) j x).1
        (slot574 P b (partner574 e i) j x).2) < 1 := by
  filter_upwards [solve538 (B:=B) L₀ ι κ M C R T] with H h
  intro b hb α η v hv σ z hz n d V hV hd
  have hz' (o : Option ν₁[b]) : v ((z ∘ Option.map p₀[b]) o) =
      Real.exp (-grid522 L₀ b C R T κ M H α η o) := by
    rw [gridMap571]
    exact hz _
  obtain ⟨y,U,hy,hu⟩ := h b hb α η v hv σ _ hz' n d V hV hd
  let y' := (Equiv.piCongrLeft (fun i => P.Term i → B) e) y
  have ey (i : Fin 2 × I) : y' (e i) = y i := Equiv.piCongrLeft_apply_apply (fun i => P.Term i → B) e y i
  refine ⟨y', U ∘ e.symm, ?_, ?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    intro t
    rw [ey, Mux.score, beta574, Equiv.symm_apply_apply]
    exact hy i t
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    constructor
    · intro x
      have he : (P.rig ι 1 H true b).signal σ y' (e i) x =
          (Mux.rig L₀ ι 1 H true b).signal σ y i (assign565 P e b x) := by
        unfold Rig.signal
        rw [ey]
        refine Finset.sum_congr rfl fun t _ => ?_
        exact congrArg₂ (· * ·) rfl (congrArg σ (coeff565 P e b ι i x t).symm)
      rw [line572,eval567,Equiv.symm_apply_apply,he,ey]
      simp only [partner574,Function.comp_apply,Equiv.symm_apply_apply]
      exact (hu i).1 (assign565 P e b x)
    · intro j x
      simp only [partner574,Function.comp_apply,Equiv.symm_apply_apply]
      exact (hu i).2 j (assign565 P e b x)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slot574
#print axioms Erdos366.Skeleton.Neutral.sample574
#print axioms Erdos366.Skeleton.Neutral.partner574
#print axioms Erdos366.Skeleton.Neutral.beta574
#print axioms Erdos366.Skeleton.Neutral.solve574
