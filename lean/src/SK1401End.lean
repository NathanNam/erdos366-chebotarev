import SK1400End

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

theorem live1401 :
    (Pack).w idx = (T.w u).pull (projection1392 T i) := by
  change window1392 T p (e idx) = _
  rw [e.apply_symm_apply]
  rfl

theorem cut1401 : ((Pack).w idx).cut = (T.w u).cut := by
  rw [live1401]
  rfl

theorem band1401 :
    (Pack).band idx = (T.band u).scale (g i).val (g i).property := by
  simp only [pack1392,Equiv.apply_symm_apply,Sum.elim_inl]

theorem argument1401 (x : J → T.X) :
    arg1162 Pack idx x = arg1162 T u (x i) := by
  unfold arg1162
  rw [live1401]
  rfl

theorem quadratic1401 :
    (𝔼 x, ‖σ (arg1162 Pack idx x)‖ ^ 2) = (𝔼 x, ‖σ (arg1162 T u x)‖ ^ 2) := by
  have hx := expect_pi_eval (X:=fun _ : J => T.X) i
    (fun x => ‖σ (arg1162 T u x)‖ ^ 2)
  refine Eq.trans ?_ hx
  exact Finset.expect_congr rfl (fun x _ => by erw [argument1401])

theorem ordinary1401 :
    (g i).val * modeM1162 Pack idx σ = modeM1162 T u σ := by
  unfold modeM1162
  dsimp only
  rw [quadratic1401,band1401,cut1401]
  have hg := (g i).property.ne'
  simp only [Band.lo_scale,Band.hi_scale,mul_div_mul_left _ _ hg]
  have h₁ := (T.band u).pos.ne'
  have h₂ := (T.band u).hi_pos.ne'
  field_simp

theorem shifted1401 :
    (g i).val * (((Pack).w idx).cut.I.mass * Real.log 5 / ((Pack).band idx).lo) =
      (T.w u).cut.I.mass * Real.log 5 / (T.band u).lo := by
  rw [band1401,cut1401,Band.lo_scale]
  have hg := (g i).property.ne'
  have h₁ := (T.band u).pos.ne'
  field_simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.live1401
#print axioms Erdos366.Skeleton.Neutral.cut1401
#print axioms Erdos366.Skeleton.Neutral.band1401
#print axioms Erdos366.Skeleton.Neutral.argument1401
#print axioms Erdos366.Skeleton.Neutral.quadratic1401
#print axioms Erdos366.Skeleton.Neutral.ordinary1401
#print axioms Erdos366.Skeleton.Neutral.shifted1401
