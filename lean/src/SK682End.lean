import SK342End
import SK667End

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


open Finset
open scoped BigOperators
variable {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

theorem cap682 (ideal actual : U → V → ℝ) {ε δ A : ℝ} (b : ℕ) (m : ℝ)
    (hm : (𝔼 j, 𝔼 x, ideal j x) ≤ A + ε)
    (he : ∀ j x, |actual j x / 2 - ideal j x / 2| < δ) :
    (𝔼 j, 𝔼 x, ((b:ℝ) * actual j x / 2 + m)) ≤
      (b:ℝ) * ((A+ε)/2 + δ) + m := by
  have he₀ (j : U) (x : V) : (b:ℝ) * actual j x / 2 + m ≤
      (b:ℝ) * (ideal j x / 2 + δ) + m := by
    have h₀ := (abs_lt.mp (he j x)).2
    rw [mul_div_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) _
  refine le_trans (expect_le_expect fun j _ => expect_le_expect fun x _ => he₀ j x) ?_
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect,← expect_div]
  gcongr


open Gauss PowerPrice Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {K X J D : Type} [Fintype D] [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J D N) (b : ℝ)
  {F : Type} [Field F]
local notation "ν₀" => Var (P.Assign b) P.Term
set_option maxHeartbeats 13500000
set_option maxRecDepth 32000

theorem envelope682 {Λ : Type} [Fintype Λ] [Nonempty Λ]
    (hb : 0 < b) (B : ℕ) (hB : 0 < B)
    (α : ℝ) (χ : Λ → ν₀ → F) (hχ : ∀ j, phases209 (χ j))
    (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (s : ν₀ → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - b*sensorF210 P b α l)))
    (y : Λ → P.Assign b → D → ℂ) (W : Λ → Matrix D D ℂ)
    (q : Λ → P.Assign b → (D → Fin (Nat.card (P.Assign b))) → ℂ)
    (u : Λ → P.Assign b → ℝ) (price ε δ : ℝ) :
    letI := Fintype.ofFinite (P.Assign b)
    let C := fun i => -(Real.log (b*(P.weight i * Real.exp (-2*α))/B))/2
    (∀ j x k, q j x k =
      (∏ i : D, PowerPrice.mark (send290 (route290 P b)
        ((fun o => τ (lift209 (χ j) o) * z o) ∘ some)) i (k i)) *
        hermiteR B (y j x) (W j) (index250 (X:=P.Assign b) k)) →
    (𝔼 j, 𝔼 x, u j x) ≤ price + ε →
    (∀ j x, (W j).IsSymm ∧ ‖two251 C (W j)‖ < 1 ∧
      |Erdos366.Change.Q (two251 C (W j)) (one251 C (y j x))/2 - u j x/2| < δ) →
    ∃ g : Λ → P.Assign b → ℝ, (∀ j x, 0 ≤ g j x) ∧
      (𝔼 j, 𝔼 x, g j x) ≤ (B:ℝ)*((price + ε)/2 + δ) +
        (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign b))) ∧
      ∀ j x, (∑ᶠ k, ‖q j x k‖^2) ≤ Real.exp (2*g j x) := by
  let := Fintype.ofFinite (P.Assign b)
  intro C hq hu h
  let v := fun j x => Erdos366.Change.Q (two251 C (W j)) (one251 C (y j x))
  let m := (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign b)))
  have hv (j : Λ) (x : P.Assign b) :=
    actual342 P hb B hB α (χ j) (hχ j) τ z s M hs hz (y j x) (W j) (q j x) (hq j x)
      (h j x).1 (h j x).2.1
  exact ⟨fun j x => (B:ℝ)*v j x/2+m,fun j x => (hv j x).1,
    cap682 u v B m hu (fun j x => (h j x).2.2),fun j x => (hv j x).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cap682
#print axioms Erdos366.Skeleton.Neutral.envelope682
