import SK537End
import SK418End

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


open WindowPrice
local notation "ν[" a "]" => Var (P.Assign a) P.Term

omit [Fintype X] [Fintype J] in
theorem zero540 (H b α ε : ℝ) :
    ∀ o ∈ unitSet302 (noise298 P b), grid522 P b C R T κ M H α ε o = 0 := by
  intro o ho
  obtain ⟨j,hj,rfl⟩ := mem302 ho
  change modeW291 P b true (sensorW210 P H b α ε) j + κ/b * shift384 P b C R T j = 0
  rw [quiet298 P H b α ε j hj,noise384 P b C R T j hj,mul_zero,add_zero]

theorem radius540 {B : Type} [Field B] :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ,
    ∀ (n : ℕ) (d : I → F)
      (V : ∀ k, Mux.Assign A[k] b → Data382 (aux342 A[k] b F) N),
    (∀ k x, fixed417 A[k] b (d k) (V k x)) →
    ∀ (a : Arena F B) (p : PriceAt B), a.Generic p → (∀ k, p.av (a.emb (d k)) ≤ Real.exp (1/b)) →
    ∀ i x, p.av (y404 (unitSet302 (noise298 P b)) (line537 P b ι H n V)
        a (grid522 P b C R T κ M H α ε) i x) ≤ 1 := by
  filter_upwards [eventually_all.mpr (fun k => reserve413 (F:=F) (B:=B)
    A[k] κ M 1 (fun i => C (i,k)) (fun i => R (i,k)) T)] with H h
  intro b hb α ε n d V hV a p hp hd
  rintro ⟨i,k⟩ x
  let w := grid522 P b C R T κ M H α ε
  let z := a.x w ∘ Option.map (slot522 P k b)
  have hz : ∀ o, p.av (z o) =
      Real.exp (-grid418 A[k] κ M (fun i => C (i,k)) (fun i => R (i,k)) T H b α ε o) := by
    intro o
    rw [restrict522]
    exact hp.av_x w _
  have he := h k b hb α ε p.av a.emb z hz
  have hn := noise398 A[k] H b α ε κ M (fun i => C (i,k)) (fun i => R (i,k)) T p.av z hz
  have hq : 1 ≤ Real.exp (1/b) := Real.one_le_exp_iff.mpr (by positivity)
  change p.av (ev331 (noise298 P b) a.emb (a.x w) (line537 P b ι H n V (i,k) x)) ≤ 1
  rw [read537]
  exact pair417 A[k] b (Mux.rig A[k] ι 1 H true b) n (d k) (V k) (hV k)
    p.av p.ultra a.emb z hq (hd k) hn he i (project521 P k b x)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zero540
#print axioms Erdos366.Skeleton.Neutral.radius540
