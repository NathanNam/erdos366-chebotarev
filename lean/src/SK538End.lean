import SK537End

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


open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic WindowPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J I F : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] {A : Env X} [Fintype J] [Fintype I] {N : ℕ}
    (P : Mux K A J (Fin 2 × I) N) (ι : K →+* F)
    (κ M : ℝ) (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
local notation "A[" k "]" => sub521 P k
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

def beta538 (i : Fin 2 × I) (j : Fin (N+1)) := κ * before385 (targets384 C R T i) j
local notation "β₀" => beta538 κ C R T

theorem solve538 {B : Type} [Field B] :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α η : ℝ,
    ∀ (v : AbsoluteValue B ℝ), IsNonarchimedean v → ∀ (σ : F →+* B)
    (z : Option (Var (P.Assign b) P.Term) → B),
    (∀ o, v (z o) = Real.exp (-grid522 P b C R T κ M H α η o)) →
    ∀ (n : ℕ) (d : I → F) (V : ∀ k, Mux.Assign A[k] b → Data382 (aux342 A[k] b F) N),
    (∀ k, (∀ x, fixed417 A[k] b (d k) (V k x)) ∧ (∃ x, shared431 A[k] b (V k) x) ∧
      local431 A[k] b (V k)) →
    (∀ k, v (σ (d k)) ≤ Real.exp (1/b)) →
    ∃ (y : ∀ i, P.Term i → B) (U : Fin 2 × I → Fin N → 𝓞 K → Seed b → B),
      (∀ i t, v (y i t) = Real.exp (-(P.score 1 H 0 β₀ i t / b))) ∧
      ∀ i, (∀ x, ev331 (noise298 P b) σ z (line537 P b ι H n V i x) =
        (P.rig ι 1 H true b).signal σ y i x +
        ∑ j, y i (j.succ,some (P.core i)) *
          U i j (slot536 P b (partner536 i) j x).1 (slot536 P b (partner536 i) j x).2) ∧
      ∀ j x, v (U i j (slot536 P b (partner536 i) j x).1
        (slot536 P b (partner536 i) j x).2) < 1 := by
  filter_upwards [eventually_all.mpr (fun k => reserve413 (F:=F) (B:=B)
    A[k] κ M 1 (fun i => C (i,k)) (fun i => R (i,k)) T)] with H hH
  intro b hb α η v hv σ z hz n d V hV hd
  have hq : 1 ≤ Real.exp (1/b) := Real.one_le_exp_iff.mpr (by positivity)
  choose base hs using fun k => (hV k).2.1
  have hv' (k : I) (o) : v ((z ∘ Option.map (slot522 P k b)) o) =
      Real.exp (-grid418 A[k] κ M (fun i => C (i,k)) (fun i => R (i,k)) T H b α η o) := by
    rw [restrict522]
    exact hz _
  choose y U hy hU using fun k =>
    solve434 A[k] b κ M (fun i => C (i,k)) (fun i => R (i,k)) T H α η
      v σ (z ∘ Option.map (slot522 P k b)) (Mux.rig A[k] ι 1 H true b)
      n (d k) (V k) (base k) (hV k).1 (hs k) (hV k).2.2 hv hq (hd k) (hv' k)
      (hH k b hb α η v σ _ (hv' k))
  refine ⟨fun i => y i.2 i.1,fun i => U i.2 i.1,fun i t => hy i.2 i.1 t,?_⟩
  rintro ⟨i,k⟩
  constructor
  · intro x
    rw [read537,signal537]
    exact (hU k i).1 (project521 P k b x)
  · exact fun j x => (hU k i).2 j (project521 P k b x)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.beta538
#print axioms Erdos366.Skeleton.Neutral.solve538
