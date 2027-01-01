import SK688End
import SK687End
import SK678End
import SK398End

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


open Erdos366.Sim
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

open Gauss PowerPrice WindowPrice Erdos366.Chain
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (R : Rig F (P.Assign b) P.Term)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)

open Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable (L : PriceModel) (σ : F →+* L.K)
local notation "ν[" k "]" => Var (P.Assign k) P.Term
set_option maxHeartbeats 6400000

open Matrix
variable [CharZero F] [IsAlgClosed F] [Fintype I] [Fintype J]
    (ι a : K →+* F) (ρ : I → ℝ) (T₀ : Matrix D D ℂ)
set_option maxHeartbeats 13000000
set_option maxRecDepth 31000

theorem cold689 (hf : ∀ c, L.av (σ c) ≤ 1)
    (κ M : ℝ) (C : D → ℝ)
    (R₀ : D → Fin (bs.length+1) → ℝ) (T : Fin bs.length → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α η : ℝ, 0 ≤ η →
    let w := modeW291 P b true (sensorW210 P H b α η)
    let s := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R₀ T))
    ∀ z : Option ν[b] → L.K, (∀ o, L.av (z o) = Real.exp (-s o)) →
    ∀ (φ : K →+* ℂ) (d : ℝ) (ps : Program I D K) (B : Matrix D D K)
      (r : D → MvPolynomial I K) (Z : Matrix D D (MvPolynomial I K)),
      Prepared ρ T₀ φ d bs ps → (∀ i, MvPolynomial.constantCoeff (r i) = 0) →
      (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) →
      let ev := ev331 (noise298 P b) σ z
      (∀ i x, L.av (ev (raw677 P b hb ι a ι ps B r H x i)) ≤ 1) ∧
      (∀ i j, L.av (ev (matrix678 P b hb ι Z i j)) ≤ 1) ∧
      ∀ i j, L.av (PowerPrice.mark (send290 (route290 P b) (z ∘ some)) i j) ≤ 1 := by
  filter_upwards [pulses688 P hb L σ κ M C R₀ T] with H hH
  intro b hb₀ α η hη w s z hz φ d₀ ps B r Z hp hr hZ ev
  let U := noise298 P b
  let V := aux342 P b F
  let f := (MvPolynomial.C : F →+* V).comp ι
  let g := ev.comp f
  let y := coords675 (F:=F) P b hb
  have hg (c : K) : g c ∈ L.int := by
    simp only [g,f,RingHom.comp_apply,ev,ev331,MvPolynomial.eval₂Hom_C]
    exact hf _
  have h1 (j : I) : (ev ∘ y) j ∈ L.int := (hH b hb₀ α η z hz j).1
  have h2 (j : I) : (1-z none) * (ev ∘ y) j ∈ L.int := (hH b hb₀ α η z hz j).2
  have he (p : MvPolynomial I K) :
      ev (MvPolynomial.eval₂ f y p) = MvPolynomial.eval₂ g (ev ∘ y) p :=
    MvPolynomial.eval₂_comp_left ev f y p
  refine ⟨?_,?_,marker399 P H b α η κ M hb₀ hη C R₀ T L.av z hz⟩
  · intro i x
    let Y := P.rig ι 1 H true b
    have hl := local398 P H b α η κ M C R₀ T Y L.av L.ultra σ z hf hz x
    have hn := noise398 P H b α η κ M C R₀ T L.av z hz
    have ha (j : ℕ) (k : D) : ev (live675 P b Y x j k) ∈ L.int := by
      unfold live675
      split
      · exact hl _ _
      · rw [map_zero]
        exact L.int.zero_mem
    have hu (k : D) : ev (final675 P b Y x k) ∈ L.int := hl _ _
    have ht : ev (MvPolynomial.X (Sum.inl none)) = z none := by
      simp [ev,ev331]
    have hq : ev ∘ (MvPolynomial.eval₂ f y ∘ r) = MvPolynomial.eval₂ g (ev ∘ y) ∘ r :=
      funext (fun j => he (r j))
    change (ev ∘ line674 f y (MvPolynomial.X (Sum.inl none))
      (live675 P b Y x) (reverse676 P b a x) (final675 P b Y x)
      ps e (B.map f) (MvPolynomial.eval₂ f y ∘ r)) i ∈ L.int
    rw [lineMap674,ht,hq]
    exact head687 L.int g (ev ∘ y) (z none) ρ T₀ _ _ _ hp hg h1 h2 ha
      (reverse688 P b L σ a z hf hn x) hu e _ (fun i j => hg (B i j)) r hr i
  · intro i j
    change ev (diff331 U * MvPolynomial.eval₂ f y (Z i j)) ∈ L.int
    rw [map_mul,he]
    have hd : ev (diff331 U) = 1-z none := delta331 U σ z
    rw [hd]
    exact gated686 L.int g (ev ∘ y) _ hg h1 h2 _ (hZ i j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold689
