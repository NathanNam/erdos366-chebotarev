import SK533End
import SK467End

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
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

theorem cold534 (κ M : ℝ) (C : Fin 2 × I → ℝ)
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
    let z := S.arena.x (grid522 P b C R T κ M H α η)
    let f := ev331 U S.arena.emb z
    (∀ (i : Fin 2 × I) x, S.cold.av (f (line382 (p x i.2) i.1)) ≤ 1) ∧
      (∀ i j, S.cold.av (f (E i j)) ≤ 1) ∧
      ∀ i j, S.cold.av (PowerPrice.mark (send290 (route290 P b) (z ∘ some)) i j) ≤ 1 := by
  filter_upwards [eventually_all.mpr (fun k => eventual396 (B:=S.B) (F:=F)
    A[k] κ M (fun i => C (i,k)) (fun i => R (i,k)) T)] with H hH
  intro b hb α η hη n φ W x₀ U Y D L p E z f
  have hv : ∀ o, S.cold.av (z o) = Real.exp (-grid522 P b C R T κ M H α η o) :=
    S.generic_cold.av_x _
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

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold534
