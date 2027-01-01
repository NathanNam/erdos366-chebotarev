import SK470End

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


section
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

theorem uniform499
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ w : F, IsPrimitiveRoot w (2*(m+1)) →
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
  intro w hw
  obtain ⟨n₀,hM⟩ := hm
  refine ⟨n₀,?_⟩
  filter_upwards [hM] with M hm'
  intro n hn H α b hb φ x₀ Q hQ τ hv z hz
  have hg := hm' n hn (τ w) (hw.map_of_injective τ.injective) τ W₀
    (hs τ).1 b α _ z hz
  have ha := cap466 (m:=m) P b τ z ι W₀ w H φ n b hb (by exact_mod_cast hb) x₀ Q hQ
    hw.pow_eq_one hv hp hd hr (hs τ).1 (hs τ).2 hz (scale469 P α b hb) hg
  rw [remove468 P b τ ι W₀] at ha
  exact ha

end

open scoped BigOperators
open Erdos366.Prices.Cut Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] (P : WindowPrice.Mux K A J (Fin 2) N)
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {ι : K →+* F} (S : Gauss.System ι)
set_option maxHeartbeats 12000000
set_option maxRecDepth 17000

variable (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)
    (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1)
local notation "W₀" => frame465 q u F hq hu
local notation "R₀" => (fun i j => (q i j:ℝ))
local notation "T₀" => (fun j => (height465 (u j):ℝ))

theorem joint499 (κ α : ℝ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ w : F, IsPrimitiveRoot w (2*(m+1)) →
    ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
    ∀ n ≥ n₀, ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 ≤ η →
    letI := Fintype.ofFinite (P.Assign b)
    let U := noise298 P b
    let Y := P.rig ι 1 H true b
    let L := fun v : InfinitePlace K => packet444 P b (mirror446 ι v.embedding) W₀
    let D := recode290 Y.trial (route290 P b)
    let z := S.arena.x (grid418 P κ M (center469 P α) R₀ T₀ H b α η)
    let f := ev331 U S.arena.emb z
    let y := fun v i x => f (output417 P b Y n (L v) i x)
    ∃ Q : InfinitePlace K → P.Assign b → (Fin 2 → Fin (Nat.card (P.Assign b))) → aux342 P b F,
    ∀ v : InfinitePlace K,
      (∀ x k, (∀ i, k i = 0) → Q v x k = 0) ∧
      (⟨D.gears.idx,D.gears.lay,original300 D U (Q v) S.arena.emb z⟩ :
        Fam S.cold.lab.K (P.Assign b)) ∈
        (∑ i : Fin 2, (Leg.power S.cold.lab (y v i)).atSite (Y.trial.site i)).lower ∧
      ∀ τ : F →+* ℂ, v = InfinitePlace.mk (τ.comp ι) →
      ∀ t : Option (Var (P.Assign b) P.Term) → ℂ,
      shell455 P b t α M (center469 P α) R₀ T₀ →
      ∃ g : cycle466 m N → P.Assign b → ℝ,
        (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ rate469 P ι W₀ τ b ε δ ∧
        ∀ j x, (∑ᶠ l, ‖original300 D U (Q v) τ
          (fun o => τ (lift209 (phases466 P b w j) o) * t o) x l‖^2) ≤ Real.exp (2*g j x) := by
  filter_upwards [uniform499 P ι q u hq hu hp hd he hd'] with m hm
  intro w hw
  obtain ⟨n₀,hM⟩ := hm w hw
  refine ⟨n₀,?_⟩
  filter_upwards [hM] with M hM'
  filter_upwards [obtain467 P S κ M (center469 P α) R₀ T₀] with H hH
  intro n hn b hb η hη U Y L D z f y
  let x₀ : P.Assign b := Classical.ofNonempty
  choose Q h₀ hQ hc using fun v : InfinitePlace K =>
    hH b (by exact_mod_cast hb) α η hη n b v.embedding W₀ x₀
  refine ⟨Q,fun v => ⟨h₀ v,hc v,?_⟩⟩
  intro τ hv
  exact hM' n hn H α b hb v.embedding x₀ (Q v) (hQ v) τ
    ((InfinitePlace.mk_embedding v).trans hv)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform499
#print axioms Erdos366.Skeleton.Neutral.joint499
