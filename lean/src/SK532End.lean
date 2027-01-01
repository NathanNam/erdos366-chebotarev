import SK522End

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


open PowerPrice Finset WindowPrice
variable {K X J I : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
    (P : Mux K A J (Fin 2 × I) N) [Fintype I] [Fintype X] [Fintype J]
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (ι : K →+* F)
local notation "A[" k "]" => sub521 P k
set_option maxHeartbeats 4500000
set_option maxRecDepth 23000

theorem uniform532 (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    {r : I → ℝ} (h₀ : ∀ k, 0 ≤ r k) (hr : ∀ k, r k < 1)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ n ≥ n₀,
    ∀ (ω : ℂ), IsPrimitiveRoot ω (2*(m+1)) → ∀ (τ : F →+* ℂ) (W : I → Frame442 F N)
    (h : ∀ k, sizes458 τ (W k) (fun i => R (i,k)) T (r k)) (b α : ℝ) (C : Fin 2 × I → ℝ)
    (z : Option (Var (P.Assign b) P.Term) → ℂ) (hz : ∀ o, ‖z o‖ =
      Real.exp (o.elim (-M) (fun l => shift384 P b C R T l - b*sensorF210 P b α l))),
    ∀ k x, good450 m n (z none) ω ε δ
      (tail455 A[k] b τ (z ∘ Option.map (slot522 P k b)) x 0 (W k).r)
      (tail455 A[k] b τ (z ∘ Option.map (slot522 P k b)) x 1 (W k).s)
      (List.ofFn (rows458 A[k] b τ (z ∘ Option.map (slot522 P k b)) ι (W k)
        (hr k) (h k) (shell522 P k b C R T α M z hz) x)) := by
  filter_upwards [eventually_all.mpr (fun k => family458 A[k] ι
    (fun i => R (i,k)) T (h₀ k) (hr k) he hd)] with m hm
  choose d hM using hm
  refine ⟨univ.sup d,?_⟩
  filter_upwards [eventually_all.mpr hM] with M hm'
  intro n hn ω hw τ W h b α C z hz k x
  exact hm' k n (le_trans (le_sup (f:=d) (mem_univ k)) hn) ω hw τ (W k) (h k)
    b α (fun i => C (i,k)) (z ∘ Option.map (slot522 P k b)) (shell522 P k b C R T α M z hz) x

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform532
