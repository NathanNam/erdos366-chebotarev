import SK465End
import SK466End
import SK468End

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


open scoped BigOperators
open PowerPrice Finset WindowPrice
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
    [Fintype X] [Nonempty X] [Fintype J]
    (P : WindowPrice.Mux K A J (Fin 2) N) (ι : K →+* F)
    (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)
    (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1)
local notation "W₀" => frame465 q u F hq hu
local notation "R₀" => (fun i j => (q i j:ℝ))
local notation "T₀" => (fun j => (height465 (u j):ℝ))
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000

def center469 (α : ℝ) (i : Fin 2) := -(Real.log (P.weight i * Real.exp (-2*α)))/2

omit [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] [Fintype J] in
theorem scale469 (α : ℝ) (b : ℕ) (hb : 0 < b) :
    center469 P α = (fun i => -(Real.log ((b:ℝ)*(P.weight i * Real.exp (-2*α))/b))/2) := by
  funext i
  rw [mul_comm (b:ℝ),mul_div_cancel_right₀ _ (by exact_mod_cast hb.ne' : (b:ℝ) ≠ 0)]
  rfl

def rate469 (W : Frame442 F N) (τ : F →+* ℂ) (b : ℕ) (ε δ : ℝ) :=
  (b:ℝ) * ((1+ε) * mean468 P τ ι W + δ) +
    (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))

theorem uniform469
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ w : F, IsPrimitiveRoot w (2*(m+1)) ∧
    ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ n ≥ n₀, ∀ H α : ℝ, ∀ b : ℕ, 0 < b →
    ∀ (φ : K →+* ℂ) (x₀ : P.Assign b)
    (Q : P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → aux342 P b F),
    witness463 P b ι W₀ H φ n b x₀ Q →
    ∀ τ : F →+* ℂ, InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι) →
    ∀ z : Option (Var (P.Assign b) P.Term) → ℂ,
    shell455 P b z α M (center469 P α) R₀ T₀ →
    letI := Fintype.ofFinite (P.Assign b)
    let Y := recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
    ∃ g : cycle466 m N → P.Assign b → ℝ,
      (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ rate469 P ι W₀ τ b ε δ ∧
      ∀ j x, (∑ᶠ l, ‖original300 Y (noise298 P b) Q τ
        (fun o => τ (lift209 (phases466 P b w j) o) * z o) x l‖^2) ≤ Real.exp (2*g j x) := by
  obtain ⟨r,h₀,hr,hs⟩ := simultaneous465 q u hq hu F
  filter_upwards [family458 P ι R₀ T₀ h₀ hr he hd'] with m hm
  have : NeZero (2*(m+1)) := ⟨by omega⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F (2*(m+1))
  obtain ⟨n₀,hM⟩ := hm
  refine ⟨w,hw,n₀,?_⟩
  filter_upwards [hM] with M hm'
  intro n hn H α b hb φ x₀ Q hQ τ hv z hz
  have hg := hm' n hn (τ w) (hw.map_of_injective τ.injective) τ W₀
    (hs τ).1 b α _ z hz
  have ha := cap466 (m:=m) P b τ z ι W₀ w H φ n b hb (by exact_mod_cast hb) x₀ Q hQ
    hw.pow_eq_one hv hp hd hr (hs τ).1 (hs τ).2 hz (scale469 P α b hb) hg
  rw [remove468 P b τ ι W₀] at ha
  exact ha

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.center469
#print axioms Erdos366.Skeleton.Neutral.scale469
#print axioms Erdos366.Skeleton.Neutral.rate469
#print axioms Erdos366.Skeleton.Neutral.uniform469
