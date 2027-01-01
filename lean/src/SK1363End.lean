import SK1362End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 1350000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) 
    (S c off : ℝ)


variable {T : Test1162 K} (P : Page1181 T a) (δ₀ : Fin T.m → ℝ)

theorem taps1363 {ι : Type} {u : Ultrafilter ι} (C : Series u) {X : Type}
    [Fintype X] [Nonempty X] (D : Env X) (t : List (Full1180 X)) :
    ∃ b : ℝ, (join1180 C D t).UB ⊥ (Asymptotic.const u b) := by
  obtain ⟨I,hI⟩ := D.typed_exists
  induction t with
  | nil => exact ⟨0, by rw [join1180,map_zero]; exact Read.ub_refl _⟩
  | cons l t ih =>
    obtain ⟨b,hb⟩ := ih
    have hl : D.Typed I l.f := hI.post l.f
    have h := Read.tap_ub (L:=C) (A:=fun _ => D) (f:=fun _ => l.f) l.site 0
      (.of_forall fun _ => hl)
    rw [Read.tap_zero,Asymptotic.mk_const] at h
    have h' := h.sup hb
    rw [sup_bot_eq,← map_add] at h'
    exact ⟨_, h'⟩

theorem windows1363 [M.WindowLaws] :
    ∃ b : ℝ, ((wins1181 T a M δ₀).comap (fun _ => P.pr) :
      Read M.series (fun _ => P.env)).UB ⊥ (Asymptotic.const M.U b) := by
  rw [windows1181 T a M δ₀ P.localMap]
  let R := fun i => ((T.w i).pull P.localMap).read M (T.band i) (T.h i - a)
      ((T.w i).slope v κ + δ₀ i)
  have h (i : Fin T.m) : ∃ b : ℝ, (R i).UB ⊥ (Asymptotic.const M.U b) := by
    let w := (T.w i).pull P.localMap
    let x := T.h i - a
    let y := (T.w i).slope v κ + δ₀ i
    exact ⟨_, (w.read_ub_bot M (D:=T.band i) (le_max_right x 0) (le_max_right y 0)).mono
      (w.read_mono M (le_max_left ..) (le_max_left ..)) le_rfl⟩
  choose b hb using h
  refine ⟨∑ i, b i,?_⟩
  rw [map_sum]
  simpa using Read.ub_finset_sup (d:=univ) (R:=R) (S:=fun _ => ⊥)
    (e:=fun i => Asymptotic.const M.U (b i)) (fun i _ => hb i)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.taps1363
#print axioms Erdos366.Skeleton.Neutral.windows1363
