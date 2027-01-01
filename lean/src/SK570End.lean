import SK569End
import SK564End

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


open PowerPrice WindowPrice Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D D' : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (e : D' ≃ D) (b : ℝ)
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
local notation "L₀" => shuffle565 P e
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "ν₁" => Var (Mux.Assign L₀ b) (Mux.Term L₀)

variable [Fintype D] [Fintype D'] [Fintype X] [Fintype J] [Nonempty X]
    {F B : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field B]
    (ι : K →+* F) (H : ℝ) (σ : F →+* B)
local notation "Y₀" => P.rig ι 1 H true b
local notation "Y₁" => Mux.rig L₀ ι 1 H true b
local notation "R₀" => recode290 (Rig.trial Y₀) (route290 P b)
local notation "R₁" => recode290 (Rig.trial Y₁) (route290 L₀ b)
local notation "p₀" => rename565 P e b
local notation "a₀" => assign565 P e b
local notation "k₀" => idx565 P e b

local notation "U₀" => noise298 P b
local notation "U₁" => noise298 L₀ b
local notation "Q₁" => Mux.Assign L₀ b → (D' → Fin (Nat.card (Mux.Assign L₀ b))) → aux342 L₀ b F

open scoped BigOperators

theorem finite570 [NumberField K] (S : Gauss.System ι) (a : Plane) (Q : Q₁)
    (z : Option ν₀ → S.B) (y : D' → Mux.Assign L₀ b → S.B)
    (hy : ∀ i x, S.cold.av (y i x) ≤ 1)
    (hc : gear564 a (original300 R₁ U₁ Q S.arena.emb (z ∘ Option.map p₀)) ∈
      (∑ i, (Leg.power S.cold.lab (y i)).atSite a).lower) :
    gear564 a (original300 R₀ U₀ (move567 P e b Q) S.arena.emb z) ∈
      (∑ i, (Leg.power S.cold.lab (fun x => y (e.symm i) (a₀ x))).atSite a).lower := by
  exact lower564 S.cold.lab a a₀ e y (fun i x => y (e.symm i) (a₀ x))
    hy (fun i x => by simp only [Equiv.symm_apply_apply])
    _ _ (original569 P e b ι H S.arena.emb Q z) hc

theorem shell570 {Λ : Type} [Fintype Λ] (Q : Q₁)
    (τ : F →+* ℂ) (χ : Λ → ν₁ → F) (t : Option ν₀ → ℂ) (budget : ℝ) :
    letI := Fintype.ofFinite (P.Assign b)
    letI := Fintype.ofFinite (Mux.Assign L₀ b)
    (∃ g : Λ → Mux.Assign L₀ b → ℝ,
      (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ budget ∧
        ∀ j x, (∑ᶠ k, ‖original300 R₁ U₁ Q τ
          (fun o => τ (lift209 (χ j) o) * t (Option.map p₀ o)) x k‖^2) ≤ Real.exp (2*g j x)) →
    ∃ g : Λ → P.Assign b → ℝ,
      (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ budget ∧
        ∀ j x, (∑ᶠ k, ‖original300 R₀ U₀ (move567 P e b Q) τ
          (fun o => τ (lift209 (χ j ∘ (p₀).symm) o) * t o) x k‖^2) ≤ Real.exp (2*g j x) := by
  let := Fintype.ofFinite (P.Assign b)
  let := Fintype.ofFinite (Mux.Assign L₀ b)
  rintro ⟨g,hg,hl,hs⟩
  refine ⟨fun j x => g j (a₀ x), fun j x => hg j _, ?_, ?_⟩
  · have he (j : Λ) : (𝔼 x, g j (a₀ x)) = 𝔼 x, g j x :=
      Fintype.expect_equiv a₀ _ _ (fun _ => rfl)
    simp only [he]
    exact hl
  · intro j x
    have ht : (fun o => τ (lift209 (χ j ∘ (p₀).symm) o) * t o) ∘ Option.map p₀ =
        fun o => τ (lift209 (χ j) o) * t (Option.map p₀ o) := by
      funext o
      cases o with
      | none => rfl
      | some l =>
        change τ (χ j ((p₀).symm (p₀ l))) * _ = τ (χ j l) * _
        rw [Equiv.symm_apply_apply]
    rw [norm569,ht]
    exact hs j _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finite570
#print axioms Erdos366.Skeleton.Neutral.shell570
