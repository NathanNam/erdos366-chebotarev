import SK565End
import SK523End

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

open Finset

theorem path566 {B : Type} [CommMonoid B] (z : ν₀ → B) (l : ν₁) :
    send290 (route290 L₀ b) (z ∘ rename565 P e b) l =
      send290 (route290 P b) z (rename565 P e b l) := by
  have hp (i : D') (j : Fin (N+1)) :
      (∏ t ∈ prefix290 L₀ b i j, (z ∘ rename565 P e b) t) =
        ∏ t ∈ prefix290 P b (e i) j, z t := by
    rw [prefix290,prefix290,prod_map,prod_map]
    rfl
  rcases l with ⟨i,j,_|u⟩|⟨i,j⟩
  · exact hp i j
  · change (∏ t ∈ insert (.inl ⟨i,j,some u⟩ : ν₁) (prefix290 L₀ b i j),
        (z ∘ rename565 P e b) t) =
      ∏ t ∈ insert (.inl ⟨e i,j,some u⟩ : ν₀) (prefix290 P b (e i) j), z t
    rw [prod_insert (absent290 L₀ b i j u),prod_insert (absent290 P b (e i) j u),hp]
    rfl
  · rfl

theorem sensor566 (H α ε : ℝ) (l : ν₁) :
    sensorW210 L₀ H b α ε l = sensorW210 P H b α ε (rename565 P e b l) ∧
    sensorF210 L₀ b α l = sensorF210 P b α (rename565 P e b l) := by
  rcases l with ⟨i,t⟩|⟨i,j⟩ <;> exact ⟨rfl,rfl⟩

theorem levels566 (H α ε : ℝ) (l : ν₁) :
    modeW291 L₀ b true (sensorW210 L₀ H b α ε) l =
      modeW291 P b true (sensorW210 P H b α ε) (rename565 P e b l) := by
  rcases l with ⟨i,j,_|a⟩|⟨i,j⟩
  · cases j using Fin.cases <;> rfl
  · rfl
  · rfl


variable [Fintype D] [Fintype D']
theorem noise566 (l : ν₁) :
    rename565 P e b l ∈ noise298 P b ↔ l ∈ noise298 L₀ b := by
  constructor
  · intro h
    obtain ⟨i,j,a,he⟩ := split523 P b h
    obtain ⟨k,rfl⟩ := e.surjective i
    have hl : (Sum.inl ⟨k,j,some a⟩ : ν₁) = l := (rename565 P e b).injective he
    exact hl ▸ mem432 L₀ b k j a
  · intro h
    obtain ⟨i,j,a,rfl⟩ := split523 L₀ b h
    exact mem432 P b (e i) j a


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.path566
#print axioms Erdos366.Skeleton.Neutral.sensor566
#print axioms Erdos366.Skeleton.Neutral.levels566
#print axioms Erdos366.Skeleton.Neutral.noise566
