import SK535End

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


open Erdos366.Prices.Cut Gauss PowerPrice Erdos366.Hermite WindowPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J I : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : Mux K A J (Fin 2 × I) N)
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
  {ι : K →+* F} (S : Gauss.System ι)
local notation "A[" k "]" => sub521 P k
set_option maxHeartbeats 4100000
set_option maxRecDepth 24000

theorem grid563 (κ M : ℝ) (C : Fin 2 × I → ℝ)
    (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α η : ℝ, 0 ≤ η →
    ∀ (n : ℕ) (φ : K →+* ℂ) (W : I → Frame442 F N) (x₀ : P.Assign b),
    let U := noise298 P b
    let Y := P.rig ι 1 H true b
    let D : aux342 P b F := MvPolynomial.X (Sum.inl none)
    let L := fun x k => data525 P k b
      (packet444 A[k] b (mirror446 ι φ) (W k) (project521 P k b x))
    let p := fun x k => pair516 P b Y (ins331 U) n D x k (L x k)
    let E := diff331 (F:=F) U • Matrix.blockDiagonal (fun k => matrix382 (p x₀ k).x)
    ∀ z : Option (Var (P.Assign b) P.Term) → S.B,
    (∀ o, S.cold.av (z o) = Real.exp (-grid522 P b C R T κ M H α η o)) →
    let f := ev331 U S.arena.emb z
    (∀ (i : Fin 2 × I) x, S.cold.av (f (line382 (p x i.2) i.1)) ≤ 1) ∧
      (∀ i j, S.cold.av (f (E i j)) ≤ 1) ∧
      ∀ i j, S.cold.av (PowerPrice.mark (send290 (route290 P b) (z ∘ some)) i j) ≤ 1 := by
  filter_upwards [eventually_all.mpr (fun k => eventual396 (B:=S.B) (F:=F)
    A[k] κ M (fun i => C (i,k)) (fun i => R (i,k)) T)] with H hH
  intro b hb α η hη n φ W x₀ U Y D L p E z hv f
  have ho (k : I) (x : P.Assign b) :
      (∀ i, S.cold.av (f (line382 (p x k) i)) ≤ 1) ∧
        S.cold.av (f (diff331 U * (p x k).x)) ≤ 1 := by
    let z' := z ∘ Option.map (slot522 P k b)
    have hv' : ∀ o, S.cold.av (z' o) =
        Real.exp (-grid418 A[k] κ M (fun i => C (i,k)) (fun i => R (i,k)) T H b α η o) := by
      intro o
      rw [restrict522]
      exact hv _
    have hg := hH k b hb α η S.cold.av S.arena.emb z' hv'
    have hn := noise398 A[k] H b α η κ M (fun i => C (i,k)) (fun i => R (i,k)) T S.cold.av z' hv'
    obtain ⟨d,_,hd⟩ := fixed444 A[k] (W k)
    exact read533 P k b ι S.cold.av S.arena.emb z H n x
      (packet444 A[k] b (mirror446 ι φ) (W k) (project521 P k b x))
      (old417 A[k] b d _ (hd _ _ _)) (scalar255 S) S.cold.ultra hn (hg 0 1)
  exact ⟨fun i x => (ho i.2 x).1 i.1,
    block533 S.cold.av f (diff331 U) (fun k => (p x₀ k).x) (fun k => (ho k x₀).2),
    marker399 P H b α η κ M hb hη C R T S.cold.av z hv⟩

open scoped BigOperators
variable [Nonempty X]

local notation "ν[" a "]" => Var (P.Assign a) P.Term

theorem uniform563 (κ α : ℝ)
    (W : I → Frame442 F N) (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    {r : I → ℝ} (h₀ : ∀ k, 0 ≤ r k) (hr : ∀ k, r k < 1)
    (h : ∀ (τ : F →+* ℂ) k, sizes458 τ (W k) (fun i => R (i,k)) T (r k) ∧ reality459 τ (W k))
    (hp : ∀ k s, (P.win (partner431 s,k)).cut.I ≤ (P.win (s,k)).cut.J)
    (hd : ∀ k s, (P.win (s,k)).d = 1)
    {ε δ : ℝ} (he : 0 < ε) (hd' : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ w : F, IsPrimitiveRoot w (2*(m+1)) →
    ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
    ∀ n ≥ n₀, ∀ b : ℕ, 0 < b → ∀ η : ℝ, 0 ≤ η →
    letI := Fintype.ofFinite (P.Assign b)
    let U := noise298 P (b:ℝ)
    let Y := P.rig ι 1 H true (b:ℝ)
    let D := recode290 Y.trial (route290 P (b:ℝ))
    ∃ Q : InfinitePlace K → P.Assign b → (Fin 2 × I → Fin (Nat.card (P.Assign b))) → aux342 P b F,
    ∀ v : InfinitePlace K,
      (∀ x k, (∀ i, k i = 0) → Q v x k = 0) ∧
      (∀ z : Option ν[(b:ℝ)] → S.B,
        (∀ o, S.cold.av (z o) =
          Real.exp (-grid522 P (b:ℝ) (center535 P α) R T κ M H α η o)) →
        let f := ev331 U S.arena.emb z
        let y := fun (i : Fin 2 × I) (x : P.Assign b) =>
          f (line382 (pair516 P (b:ℝ) Y (ins331 U) n (MvPolynomial.X (Sum.inl none)) x i.2
        (batch531 P (b:ℝ) ι v.embedding W x i.2)) i.1)
        (∀ i x, S.cold.av (y i x) ≤ 1) ∧
        (⟨D.gears.idx,D.gears.lay,original300 D U (Q v) S.arena.emb z⟩ :
        Fam S.cold.lab.K (P.Assign b)) ∈
        (∑ i, (Leg.power S.cold.lab (y i)).atSite (Y.trial.site i)).lower) ∧
      ∀ τ : F →+* ℂ, v = InfinitePlace.mk (τ.comp ι) →
      ∀ t : Option ν[(b:ℝ)] → ℂ,
      (∀ o, ‖t o‖ = Real.exp (o.elim (-M) (fun l =>
        shift384 P b (center535 P α) R T l - (b:ℝ)*sensorF210 P b α l))) →
      ∃ g : cycle466 m N → P.Assign b → ℝ,
        (∀ j x, 0 ≤ g j x) ∧ (𝔼 j, 𝔼 x, g j x) ≤ rate535 (ι:=ι) P W τ b ε δ ∧
        ∀ j x, (∑ᶠ l, ‖original300 D U (Q v) τ
          (fun o => τ (lift209 (phases526 P (b:ℝ) w j) o) * t o) x l‖^2) ≤ Real.exp (2*g j x) := by
  filter_upwards [uniform532 P ι R T h₀ hr he hd'] with m hm
  intro w hw
  obtain ⟨n₀,hM⟩ := hm
  refine ⟨n₀,?_⟩
  filter_upwards [hM] with M hM'
  filter_upwards [grid563 P S κ M (center535 P α) R T] with H hH
  intro n hn b hb η hη U Y D
  let x₀ : P.Assign b := Classical.ofNonempty
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  choose Q hz hc ha using fun v : InfinitePlace K =>
    joint531 P (b:ℝ) ι v.embedding W H n b hb hb' x₀
  refine ⟨Q,fun v => ⟨hz v,?_,?_⟩⟩
  · intro z hv f y
    obtain ⟨hy,hE,hm'⟩ := hH b hb' α η hη n v.embedding W x₀ z hv
    refine ⟨hy,?_⟩
    exact hc v S.cold.lab S.arena.emb z (up (Mux.height 1 H)) (fun _ => rfl)
      (rat255 S) hy hE hm'
  · intro τ hv t ht
    have hC : center535 P α = fun i => -(Real.log ((b:ℝ)*(P.weight i * Real.exp (-2*α))/b))/2 := by
      funext i
      rw [mul_comm (b:ℝ),mul_div_cancel_right₀ _ hb'.ne']
      rfl
    have hg := hM' n hn (τ w) (hw.map_of_injective τ.injective) τ W
      (fun k => (h τ k).1) b α (center535 P α) t ht
    exact ha v τ t w hC hw.pow_eq_one ((InfinitePlace.mk_embedding v).trans hv)
      hp hd hr (fun k => (h τ k).1) (fun k => (h τ k).2) ht hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grid563
#print axioms Erdos366.Skeleton.Neutral.uniform563
