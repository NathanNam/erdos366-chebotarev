import SK1330End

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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} 
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 62000


variable {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ j, X j → Z)

variable {D : Type} [Fintype D]
    (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

variable {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx L.series T}
    {Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j))}
    {p : ∀ j, T j → X j}

open ProbeCalculus.Internal.Ctx

variable [WindowLaws L]

theorem common1331 (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j))
    (hl : ∀ k i, 0 < l k i) (hp : Γ.Assigns A p) (c t : ℝ)
    (ha : (Γ.shift (fun _ => up c)).At (fun _ => up (-t)) p) :
    windowValue1033 I A σ proj l h f (Γ.shift (fun _ => up c)) p t =
      Γ.eval (windows1019 I A σ proj ⊥ l (fun k i => h k i - c) f) p := by
  have h₀ : Γ.At (fun _ => up 0) p := by rw [show (fun _ : L.ι => up 0) = 0 by funext; simp]; exact hp.2
  have hc : (Γ.shift (fun _ => up c)).At (fun _ => up (- -c)) p := by
    simpa using available1029 (t:=c) h₀
  rw [floor1033 I A σ proj l h f (Γ.shift (fun _ => up c)) p hp.1 hv hl ha hc]
  unfold windowValue1033
  rw [ProbeCalculus.Internal.Ctx.shift_shift,show (fun _ : L.ι => up c) + (fun _ => up (-c)) = 0 by
    funext k; simp [← up_add],ProbeCalculus.Internal.Ctx.shift_zero]
  simp only [sub_eq_add_neg]

omit [WindowLaws L] [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem low1331 (hp : Γ.Assigns A p) {c d : ℝ} (hd : d ≤ c) :
    (Γ.shift (fun _ => up c)).At (fun _ => up (- -d)) p := by
  have h₀ : Γ.At (fun _ => up 0) p := by rw [show (fun _ : L.ι => up 0) = 0 by funext; simp]; exact hp.2
  exact (available1029 (t:=c) h₀).cool (.of_forall fun _ _ => by simpa using hd)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common1331
#print axioms Erdos366.Skeleton.Neutral.low1331
