import SK684End
import SK685End
import SK689End
import SK255Scalars
import V57DenseCore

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

open Gauss PowerPrice Finset WindowPrice Erdos366.Change
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)

open Matrix Erdos366.Head Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable [Fintype J] [Fintype I] [Fintype X]
    (φ : K →+* ℂ) (C : D → ℝ) (R : D → Fin (bs.length+1) → ℝ)
    (T : Fin bs.length → ℝ) (p : D → ℝ) (μ : ℕ → D → ℂ)
local notation "ρ₀" => radii663 hb C R T
set_option maxHeartbeats 14000000
set_option maxRecDepth 33000

open scoped BigOperators
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Erdos366.Hermite
variable [Nonempty X] [DecidableEq I]
    [CharZero F] [IsAlgClosed F] [Algebra ℚ F] (ι a : K →+* F)
    (H : ℝ) (w η : F)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₁" => noise298 P b
local notation "V₁" => aux342 P b F
local notation "Y₁" => recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
local notation "Λ₁" => labels668 I bs.length N

variable [NumberField K] [IsGalois ℚ K]
set_option maxHeartbeats 28000000
set_option maxRecDepth 44000

open OAI.NumberTheory.Transcendence Erdos366.Prices.Cut
omit [NumberField K] [IsGalois ℚ K] in
theorem dense690 (hn : ¬ ComplexEmbedding.IsReal φ) : DenseRange φ := by
  apply Erdos366.Phase.coefficient_dense φ (q:=2) (by decide) ⟨((2:ℕ):K)⁻¹,by rw [map_inv₀,map_natCast]⟩
  by_contra! h
  apply hn
  rw [ComplexEmbedding.isReal_iff]
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq,Complex.conj_eq_iff_im]
  exact h x

variable (S : Gauss.System ι)
local notation "ν[" k "]" => Var (P.Assign k) P.Term

theorem actual690 (κ α : ℝ) (hv : ¬ ComplexEmbedding.IsReal φ)
    (hC : C = fun i => -(Real.log (P.weight i * Real.exp (-2*α)))/2)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (hp : ∀ i, 0 ≤ p i) (ha : Aligned ρ₀ (tail p) bs)
    (l : D → ℝ) (hi : Function.Injective l)
    (ho : ∀ i j, inlet (tail p) bs i j ≠ 0 → l j ≤ l i)
    (hc : ∀ i, (Real.exp (ρ₀ (e i)) : ℂ) = (Real.exp (C i) : ℂ) * inlet (tail p) bs i i)
    {ε δ : ℝ} (he : 0 < ε) (hδ : 0 < δ) :
    ∃ (d : ℝ) (ps : Program I D K) (B : Matrix D D K)
      (r : D → MvPolynomial I K) (Z : Matrix D D (MvPolynomial I K)),
      0 < d ∧ Prepared ρ₀ (tail p) φ d bs ps ∧ Erdos366.Head.ordered l B ∧
      (∀ i, MvPolynomial.constantCoeff (r i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∀ (b : ℕ), 0 < b → ∀ η : ℝ, 0 ≤ η →
      letI := Fintype.ofFinite (P.Assign b)
      let U := noise298 P b
      let Y := recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
      let z := S.arena.x (pad (modeW291 P b true (sensorW210 P H b α η)) +
        fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R T))
      let ev := ev331 U S.arena.emb z
      let y := fun i x => ev (raw677 P b hb ι (mirror446 ι φ) ι ps B r H x i)
      ∃ Q : P.Assign b → (D → Fin (Nat.card (P.Assign b))) → aux342 P b F,
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      (⟨Y.gears.idx,Y.gears.lay,original300 Y U Q S.arena.emb z⟩ :
        Fam S.cold.lab.K (P.Assign b)) ∈
        (∑ i, (Leg.power S.cold.lab (y i)).atSite (up (Mux.height 1 H))).lower ∧
      ∀ w u : F, IsPrimitiveRoot w n → IsPrimitiveRoot u 4 →
      ∀ τ : F →+* ℂ, InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι) →
      ∀ t : Option ν[b] → ℂ,
        (∀ o, ‖t o‖ = Real.exp (o.elim (-M) (fun j => shift384 P b C R T j -
          (b:ℝ)*sensorF210 P b α j))) →
      let χ := phase683 (N:=n) bs e P b w u
      ∃ g : labels668 I bs.length n → P.Assign b → ℝ, (∀ j x, 0 ≤ g j x) ∧
        (𝔼 j, 𝔼 x, g j x) ≤ (b:ℝ)*((price668 P hb φ p μ + ε)/2 + δ) +
          (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign b))) ∧
        ∀ j x, (∑ᶠ k, ‖original300 Y U Q τ (fun o => τ (lift209 (χ j) o) * t o) x k‖^2) ≤
          Real.exp (2*g j x) := by
  obtain ⟨M₀,d₀,ps,B,r,Z,_,hd₀,hps,hB,hr,hZ,hS,hfit⟩ :=
    joint684 P hb φ C R T p μ ι (dense690 φ hv) hs hd hp ha l hi ho hc he hδ
  refine ⟨d₀,ps,B,r,Z,hd₀,hps,hB,hr,hZ,hS,?_⟩
  filter_upwards [hfit] with n hn
  refine ⟨hn.1,?_⟩
  filter_upwards [eventually_ge_atTop M₀] with M hM
  filter_upwards [cold689 P hb S.cold.lab S.arena.emb ι (mirror446 ι φ) ρ₀ (tail p)
    (scalar255 S) κ M C R T] with H hH
  intro b hb₀ η hη U Y z ev y
  let := Fintype.ofFinite (P.Assign b)
  obtain ⟨Q,hq,hc₀,hA⟩ := hn.2 b hb₀ H α hC
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb₀
  obtain ⟨hy,hw,hm⟩ := hH b hb' α η hη z (S.generic_cold.av_x _) φ d₀ ps B r Z hps hr hZ
  refine ⟨Q,hq,hc₀ S.cold.lab S.arena.emb z (up (Mux.height 1 H))
    (fun _ => rfl) (rat255 S) hy hw hm,?_⟩
  intro w u hw hu
  exact place685 Y U Q ι φ (phase683 (N:=n) bs e P b w u)
    (fun o => Real.exp (o.elim (-M) (fun j => shift384 P b C R T j -
      (b:ℝ)*sensorF210 P b α j))) _
    (fun τ hτ => hA τ hτ w u hw hu M hM)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dense690
#print axioms Erdos366.Skeleton.Neutral.actual690
