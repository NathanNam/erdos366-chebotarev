import SK1031End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


variable {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ j, X j → Z)

variable {D : Type} [Fintype D]
    (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

open ProbeCalculus.Internal.Ctx
variable {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    (Γ : ProbeCalculus.Internal.Ctx L.series T) (p : ∀ j, T j → X j)

theorem value1032 [WindowLaws L] (hx : Γ.Assigns A p)
    (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j))
    (hl : ∀ k i, 0 < l k i) {t : ℝ} (ht : 0 ≤ t) :
    (Γ.shift (fun _ => up t)).eval
      (windows1019 I A σ proj ⊥ l (fun k i => h k i+t) f) p =
    Γ.eval (windows1019 I A σ proj ⊥ l h f) p := by
  let Δ := Γ.shift (fun _ => up t)
  have hf : Δ.At (fun _ => up t) p := by
    unfold Δ
    rw [at_shift,sub_self]
    exact hx.2
  have hy : Δ.Assigns A p := ⟨hx.1,hf.cool (.of_forall fun _ _ => by simp [ht])⟩
  have eq := evaluation1031 hx (windows1019 I A σ proj ⊥ l h f) ht
  rw [raise1019 I A σ proj ⊥ l h f hv hl ht,Read.raise_bot ht] at eq
  have he := earned1024 hy (windows1019 I A σ proj ⊥ l (fun k i => h k i+t) f)
    (fun _ => id) (up t) hf
  refine Eq.trans he.symm (Eq.trans ?_ eq)
  rw [sup_comm]
  simp only [Δ,windows1019,bot_sup_eq]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.value1032
