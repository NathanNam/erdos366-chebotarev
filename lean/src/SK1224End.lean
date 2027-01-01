import SK1223End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}


variable (f g w : M.I → M.B) (D₀ : 𝓞 K)

include hp in
theorem fixed1224 (A₁ B s : ℝ) (hB : 0 < B) (hD : D₀ ≠ 0)
    (hf : ∀ᶠ m in M.u, (M.lab m).av (f m) = exp (-(A₁ / M.b m)))
    (hg : ∀ᶠ m in M.u, (M.lab m).av (g m) = exp (-((A₁+s) / M.b m)))
    (hw : ∀ᶠ m in M.u, (M.lab m).av (w m) = exp (-((A₁+B) / M.b m)))
    (h₀ : s = 0 → ∀ᶠ m in M.u, g m = f m)
    (ht : t.Valid) (hQ : t.Q = A₁-max 0 (-s)) (ha : ∀ j, 0 ≤ a j)
    {x : ∀ k, X k → M.B} {x' : ∀ k, X k → M.R k}
    (hx : lifts982 (L:=M) I A₀ x x')
    {T : Read M.series A₀} {b : ∀ k, Body (M.series.lab k) (X k)} (hT : T.Realizes b)
    (z : ℝ) (hz : 0 ≤ z)
    (hb : ∀ᶠ k in M.U, (b k).Sep ∧ b k + Body.tap (M.series.lab k) (up z) id = b k) :
    let U := gauge1222 M f g s
    let r₀ := fun k : M.ι => M.red k (f k.1/U k.1)
    let r₁ := fun k : M.ι => M.red k (g k.1/U k.1 * M.emb D₀)
    let r₂ := fun k : M.ι => M.red k (w k.1/U k.1)
    let q := max 0 (-s)
    M.Val r₀ q ∧ M.Val r₁ (κ * (-log (v.abv D₀)) + s + q) ∧ M.Val r₂ (B+q) ∧
    (transcript1213 P₀ M ι₀ a t r₁ I (fun _ => r₂) (fun k z => r₀ k * x' k z) T).cost =
      Asymptotic.mk M.U (fun k => (raw1223 P₀ M ι₀ a t f g w D₀ x b k).cost
        (lab1216 (p:=p) P₀ M I A₀ k)) := by
  intro U r₀ r₁ r₂ q
  obtain ⟨e,he₀,he₁,he₂⟩ := signed1222 M f g w A₁ B s hB hf hg hw h₀ D₀ hD
  have hn : ∀ᶠ m in M.u, U m ≠ 0 := e.mono fun _ h => ne_zero_of_map
    (h.trans_ne (exp_pos _).ne')
  have hU : ∀ᶠ m in M.u, (M.lab m).av (U m) = exp (-(t.Q/M.b m)) := by
    rw [hQ]
    exact e
  refine ⟨he₀.2,he₁.2,he₂.2,?_⟩
  exact (price1220 P₀ M ι₀ a t hp _ _ _ hx he₀.1 he₁.1 he₂.1 ht ha U hU hT z hz hb).trans
    (rawCost1223 P₀ M ι₀ a t f g w D₀ I A₀ x U b hn)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed1224
