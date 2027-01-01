import SK1401End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable {J Y : Type} [Fintype J] {m : ℕ}
    (e : Fin m ≃ (J × Fin T.m) ⊕ Y)
    (g : J → Factor) (j : ℤ) (a : ℝ) (p : Y → Sector) (B : Y → Band)

local notation "Pack" => pack1392 T e g j a p B
local notation "A₀" => Rows.env (tree1392 T J)

open Erdos366.Sim
open scoped BigOperators
variable (σ : K →+* ℂ) (i : J) (u : Fin T.m)
local notation "idx" => e.symm (Sum.inl (i,u))

def mode1402 (u : Fin m) := (e u).elim (fun t => Q.r t.2) (fun _ => none)

theorem zero1402 (y : Y) : full1162 Pack (e.symm (.inr y)) ∧
    ((Pack).w (e.symm (.inr y))).cut.I = p y := by
  have h : (Pack).w (e.symm (.inr y)) = window1392 (J:=J) T p (.inr y) := by
    change window1392 T p (e (e.symm (.inr y))) = _
    rw [e.apply_symm_apply]
  refine ⟨⟨by rw [h]; rfl,fun x => ?_⟩,by rw [h];rfl⟩
  unfold arg1162
  rw [h]
  simpa [window1392,Win.marker] using (isIntegral_zero : IsIntegral ℤ (0 : K))

theorem full1402 (h : full1162 T u) : full1162 Pack idx := by
  refine ⟨?_,fun x => ?_⟩
  · rw [cut1401]
    exact h.1
  · erw [argument1401]
    exact h.2 (x i)

theorem legal1402 (k : Fin m) :
    match mode1402 T Q e k with
    | none => full1162 Pack k
    | some V => ∀ v x, ‖φ v (arg1162 Pack k x)‖ ≤ Real.exp (V v) := by
  obtain ⟨z,rfl⟩ := e.symm.surjective k
  cases z with
  | inl z =>
    have h := Q.legal z.2
    simp only [mode1402,Equiv.apply_symm_apply,Sum.elim_inl]
    cases he : Q.r z.2 with
    | none =>
      rw [he] at h
      exact full1402 T e g j a p B z.1 z.2 h
    | some V =>
      rw [he] at h
      intro v x
      erw [argument1401]
      exact h v (x z.1)
  | inr y =>
    simp only [mode1402,Equiv.apply_symm_apply,Sum.elim_inr]
    exact (zero1402 T e g j a p B y).1

omit [Fintype J] in
theorem shift1402 (v : InfinitePlace K) (κ : ℝ) :
    (fun k => match mode1402 T Q e k with
      | some U => κ * U v
      | none => 0) =
    shifts1394 T e (fun _ u => match Q.r u with
      | some U => κ * U v
      | none => 0) := by
  funext k
  unfold mode1402 shifts1394
  cases e k <;> rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mode1402
#print axioms Erdos366.Skeleton.Neutral.zero1402
#print axioms Erdos366.Skeleton.Neutral.full1402
#print axioms Erdos366.Skeleton.Neutral.legal1402
#print axioms Erdos366.Skeleton.Neutral.shift1402
