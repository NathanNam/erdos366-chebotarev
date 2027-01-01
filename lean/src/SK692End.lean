import SK690End
import SK691End
import SK562End
import SK404End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
open Erdos366.Chain Erdos366.Noise WindowPrice Matrix
variable {K X J D I : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype D] [DecidableEq D]
set_option maxHeartbeats 29000000
set_option maxRecDepth 43000

structure Plan692 (I D : Type) [Fintype D] [DecidableEq D] (N : ℕ) where
  bs : List (Link I D)
  len : bs.length = N
  e : D → I
  labels : Function.Bijective (Erdos366.Affine.label bs e)
  ρ : I → ℝ
  p : D → ℝ
  μ : ℕ → D → ℂ
  l : D → ℝ
  hp : ∀ i, 0 ≤ p i
  ha : Aligned ρ (tail p) bs
  hi : Function.Injective l
  ho : ∀ i j, inlet (tail p) bs i j ≠ 0 → l j ≤ l i

variable (P : Mux K A J D N) (W : Plan692 I D N) (α : ℝ)

def site692 : Mux K A J D W.bs.length := W.len.symm ▸ P

def center692 (i : D) : ℝ := -(Real.log (P.weight i * Real.exp (-2*α)))/2

def normalized692 : Prop := ∀ i,
  (Real.exp (W.ρ (W.e i)) : ℂ) = (Real.exp (center692 P α i) : ℂ) * inlet (tail W.p) W.bs i i

variable [Fintype I] [DecidableEq I] [NumberField K] (v : InfinitePlace K)

structure Run692 (K : Type) [Field K] (W : Plan692 I D N) (φ : K →+* ℂ) where
  d : ℝ
  ps : Program I D K
  B : Matrix D D K
  r : D → MvPolynomial I K
  hd : 0 < d
  hp : Prepared W.ρ (tail W.p) φ d W.bs ps
  ho : Erdos366.Head.ordered W.l B
  hr : ∀ i, MvPolynomial.constantCoeff (r i) = 0

variable [Fintype X] [Nonempty X] [Fintype J] (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term

def mean692 : ℝ := price668 (site692 P W) W.labels v.embedding W.p W.μ

def budget692 (b : ℕ) (ε δ : ℝ) : ℝ :=
  (b:ℝ) * ((mean692 P W v + ε)/2 + δ) +
    (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign b)))

variable [IsGalois ℚ K]

def amount692 (run : Run692 K W v.embedding) (κ M H η : ℝ) (b : ℕ) : ℝ :=
  let Q := site692 P W
  let Y := Mux.rig Q ι₀ 1 H true b
  let C := center692 P α
  let R := amplitudes691 C (track691 W.bs W.e W.ρ)
  let a := mirror446 ι₀ v.embedding
  let w := pad (modeW291 Q b true (sensorW210 Q H b α η)) +
    fun o : Option (Var (Mux.Assign Q b) (Mux.Term Q)) => (κ/b) * o.elim (-M) (shift384 Q b C R 1)
  amount404 (Rig.trial Y) (fun _ : D => up (Mux.height 1 H)) (unitSet302 (noise298 Q b))
    (fun i x => raw677 Q b W.labels ι₀ a ι₀ run.ps run.B run.r H x i) (S₀).arena w (S₀).cold -
    Rig.cold Y S₀ (wt (Mux.score Q 1 H 0 0) b)

theorem one692 (κ : ℝ) (hv : ¬ ComplexEmbedding.IsReal v.embedding)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (hc : normalized692 P W α) {ε δ : ℝ} (he : 0 < ε) (hδ : 0 < δ) :
    ∃ run : Run692 K W v.embedding,
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∀ (b : ℕ), 0 < b → ∀ η : ℝ, 0 ≤ η →
      ∀ w u : Ω, IsPrimitiveRoot w n → IsPrimitiveRoot u 4 →
      letI := Fintype.ofFinite (P.Assign b)
      let U := noise298 P b
      let G := P.rig ι₀ 1 H true b
      let Y := recode290 (Rig.trial G) (route290 P b)
      ∃ (s : ν[b] → ℝ) (χ : labels668 I N n → ν[b] → Ω)
        (Q : P.Assign b → (D → Fin (Nat.card (P.Assign b))) → aux342 P b Ω)
        (B : Body (S₀).cold.lab (P.Assign b)),
      (∀ i ∈ U, s i = 0) ∧ (∀ j, phases209 (χ j)) ∧
      (∀ x k, (∀ i, k i = 0) → Q x k = 0) ∧
      ((Body.view (S₀).cold.lab G.tap + B).cost G.env -
        G.cold S₀ (wt (P.score 1 H 0 0) b) = amount692 P W α v d run κ M H η b) ∧
      (let z := (S₀).arena.x (pad (modeW291 P b true (sensorW210 P H b α η)) +
        fun o : Option ν[b] => (κ/b) * o.elim (-M) s)
       (⟨Y.gears.idx,Y.gears.lay,original300 Y U Q (S₀).arena.emb z⟩ :
        Fam (S₀).cold.lab.K (P.Assign b)) ∈ B.lower) ∧
      ∀ τ : Ω →+* ℂ, v = InfinitePlace.mk (τ.comp ι₀) →
      ∀ t : Option ν[b] → ℂ, (∀ o, ‖t o‖ = Real.exp (o.elim (-M)
        (fun j => s j - (b:ℝ)*sensorF210 P b α j))) →
      ∃ g : labels668 I N n → P.Assign b → ℝ, (∀ j x, 0 ≤ g j x) ∧
        (𝔼 j, 𝔼 x, g j x) ≤ budget692 P W v b ε δ ∧
        ∀ j x, (∑ᶠ k, ‖original300 Y U Q τ (fun o => τ (lift209 (χ j) o) * t o) x k‖^2) ≤
          Real.exp (2*g j x) := by
  rcases W with ⟨bs,rfl,e,hb,ρ,p,μ,l,hp,ha,hi,ho⟩
  let C := center692 P α
  let R := amplitudes691 C (track691 bs e ρ)
  have hρ : radii663 hb C R 1 = ρ := radii691 C hb ρ
  obtain ⟨d₀,ps,B,r,Z,hd₀,hps,hB,hr,_,_,hfit⟩ :=
    actual690 P hb v.embedding C R 1 p μ ι₀ S₀ κ α hv rfl hs hd hp
      (by rw [hρ]; exact ha) l hi ho (by rw [hρ]; exact hc) he hδ
  rw [hρ] at hps
  refine ⟨⟨d₀,ps,B,r,hd₀,hps,hB,hr⟩,?_⟩
  filter_upwards [hfit] with n hn
  refine ⟨hn.1,?_⟩
  filter_upwards [hn.2] with M hM
  filter_upwards [hM] with H hH
  intro b hb₀ η hη w u hw hu U G Y
  let := Fintype.ofFinite (P.Assign b)
  obtain ⟨Q,hq,hL,hA⟩ := hH b hb₀ η hη
  let s := shift384 P b C R 1
  let z := (S₀).arena.x (pad (modeW291 P b true (sensorW210 P H b α η)) +
        fun o : Option (Var (P.Assign b) P.Term) => (κ/b) * o.elim (-M) s)
  let y := fun i x => ev331 U (S₀).arena.emb z
    (raw677 P b hb ι₀ (mirror446 ι₀ v.embedding) ι₀ ps B r H x i)
  let V := ∑ i, (Leg.power (S₀).cold.lab (y i)).atSite (up (Mux.height 1 H))
  refine ⟨s,phase683 (N:=n) bs e P b w u,Q,V,noise384 P b C R 1,
    phaseLaw683 P b w u hw hu hn.1,hq,rfl,hL,?_⟩
  exact fun τ hτ => hA w u hw hu τ ((InfinitePlace.mk_embedding v).trans hτ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Plan692
#print axioms Erdos366.Skeleton.Neutral.site692
#print axioms Erdos366.Skeleton.Neutral.center692
#print axioms Erdos366.Skeleton.Neutral.normalized692
#print axioms Erdos366.Skeleton.Neutral.Run692
#print axioms Erdos366.Skeleton.Neutral.mean692
#print axioms Erdos366.Skeleton.Neutral.budget692
#print axioms Erdos366.Skeleton.Neutral.amount692
#print axioms Erdos366.Skeleton.Neutral.one692
