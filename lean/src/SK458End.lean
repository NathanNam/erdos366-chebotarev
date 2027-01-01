import SK454End
import SK455End
import SK456End
import SK451End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 8900000

variable [CharZero F] [IsAlgClosed F] (ι : K →+* F) (W : Frame442 F N)
    {α M : ℝ} {C : Fin 2 → ℝ} {R : Fin 2 → Fin (N+1) → ℝ} {T : Fin N → ℝ}
    {r : ℝ}
set_option maxHeartbeats 17000000
set_option maxRecDepth 24000

structure sizes458 (τ : F →+* ℂ) (W : Frame442 F N)
    (R : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ) (r : ℝ) : Prop where
  left : ∀ j, R 0 j = ‖τ (W.r j)‖
  right : ∀ j, R 1 j = ‖τ (W.s j)‖
  pulse : ∀ j, T j = ‖τ (W.t j)‖
  small : ∀ j, ‖τ (W.c j)‖ ≤ r

def rows458 (hr : r < 1) (h : sizes458 τ W R T r)
    (hz : shell455 P b z α M C R T) (x : P.Assign b) (j : Fin N) : Row296 where
  x := τ (ι ((slot430 P b 0 j x).1 : K))
  y := τ (ι ((slot430 P b 1 j x).1 : K))
  a := τ (ratio442 W.r W.t j)
  b := τ (ratio442 W.s W.t j)
  c := τ (W.c j)
  z := symbol455 P b τ z x 0 j.castSucc
  t := symbol455 P b τ z x 1 j.castSucc
  α := relay454 P b τ z 0 W.r W.t j
  β := relay454 P b τ z 1 W.s W.t j
  hc := (h.small j).trans_lt hr
  hz := modulus455 P b τ z hz _ _ _
  ht := modulus455 P b τ z hz _ _ _
  hα := unit454 P b τ z 0 W.r W.t α M C R T hz h.left h.pulse j
  hβ := unit454 P b τ z 1 W.s W.t α M C R T hz h.right h.pulse j

variable [NumberField K] [Finite X]
include ι in
theorem family458 (R : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ) (hr₀ : 0 ≤ r) (hr : r < 1)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ n ≥ n₀,
      ∀ ω : ℂ, IsPrimitiveRoot ω (2*(m+1)) → ∀ (τ : F →+* ℂ) (W : Frame442 F N)
      (h : sizes458 τ W R T r) (b α : ℝ) (C : Fin 2 → ℝ)
      (z : Option (Var (P.Assign b) P.Term) → ℂ) (hz : shell455 P b z α M C R T)
      (x : P.Assign b),
      good450 m n (z none) ω ε δ (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
        (List.ofFn (rows458 P b τ z ι W hr h hz x)) := by
  obtain ⟨L,_,hX,hR,hF⟩ := envelope456 P R T
  filter_upwards [bounded451 N L hr₀ hr he hd] with m hm
  obtain ⟨n₀,hM⟩ := hm
  refine ⟨n₀,?_⟩
  filter_upwards [hM] with M hM'
  intro n hn ω hw τ W h b α C z hz x
  refine hM' n hn (z none) (le_of_eq (hz none)) ω hw _ _ ?_ ?_ _ ?_
  · rw [last455 P b τ z hz, ← h.left]
    exact hF 0
  · rw [last455 P b τ z hz, ← h.right]
    exact hF 1
  · intro j
    refine ⟨hX 0 (x.1 (P.page 0 j)) (τ.comp ι),hX 1 (x.1 (P.page 1 j)) (τ.comp ι),?_,?_,h.small j⟩
    · change ‖τ (ratio442 W.r W.t j)‖ ≤ L
      rw [norm456, ← h.left, ← h.pulse]
      exact hR 0 j
    · change ‖τ (ratio442 W.s W.t j)‖ ≤ L
      rw [norm456, ← h.right, ← h.pulse]
      exact hR 1 j


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sizes458
#print axioms Erdos366.Skeleton.Neutral.rows458
#print axioms Erdos366.Skeleton.Neutral.family458
