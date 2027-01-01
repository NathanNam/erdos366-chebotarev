import SK1166Unroll
import SK1166Multi
import SK1166Steps
import SK1166PowerBase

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
set_option maxHeartbeats 16500000
set_option maxRecDepth 65000
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ} {N : ℕ}
    (V : Fin (N+1) → D → M.I → M.B)
    (d : Fin (N+1) → D → ℝ)

theorem inside1166 (hd : ∀ k i, 0 < d k i)
    (hV : ∀ k i, ∀ᶠ m in M.u, (M.lab m).av (V k i m) = exp (-(d k i/M.b m))) :
    ∀ j i, ∀ᶠ m in M.u, V j i m ∈ (M.lab m).O := by
  intro j i
  filter_upwards [hV j i] with m hm
  apply (M.lab m).mem_O_of_lt
  rw [hm]
  exact exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (hd j i) (M.b_pos m)))

theorem prefixScale1166 (hd : ∀ k i, 0 < d k i)
    (hV : ∀ k i, ∀ᶠ m in M.u, (M.lab m).av (V k i m) = exp (-(d k i/M.b m))) :
    ∀ j i, M.Val (prefix1166 (M:=M) V i j) (tilt1166 (fun k => d k i) j) := by
  intro j i
  refine prefixTilt1166 (M:=M) V i (fun k => d k i) ?_ j
  intro k
  refine ⟨V k.succ i, ?_, Eventually.of_forall fun _ => rfl, ?_⟩
  · filter_upwards [inside1166 (M:=M) V d hd hV k.succ i,hV k.succ i] with m h₁ h₂
    refine ⟨h₁,fun h => ?_⟩
    rw [h,map_zero] at h₂
    exact (exp_pos _).ne h₂
  · apply tendsto_const_nhds.congr'
    filter_upwards [hV k.succ i] with m hm
    rw [hm,Real.log_exp,neg_neg,mul_comm (M.b m),div_mul_cancel₀ _ (M.b_pos m).ne']

variable [Fintype D] [DecidableEq D] (I : Sector) (P : Finset Nat.Primes)
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (σ : F →+* M.B)
    {X : Type} [Finite X]

/-- Reduce the actual unprojected recursion to the signal and alphabet sums.
The last tap contributes a letter, with no signal at that position. -/
theorem liftMix1166 (f : Fin N → D → X → F) (hf : ∀ k i x, IsIntegral ℤ (f k i x))
    (hV : ∀ j i, ∀ᶠ m in M.u, V j i m ∈ (M.lab m).O) :
    let A := fun _ : M.ι => Env.atom I X
    let J := Fin (N+1) × D
    let n₀ := fun k i => letter998 (L:=M) (X:=fun _ => X) P F σ J (k,i) false
    let x₀ := fun (k : Fin N) i (j : M.ι) (z : X × (J → alphabet998 M P j)) =>
      σ (f k i z.1) + n₀ k.castSucc i j z
    let B := fun (k : Fin N) m => Matrix.diagonal (fun i => V k.succ i m)
    let z₀ := raw983 (L:=M) x₀ (n₀ (Fin.last N)) B
    ∀ i, lifts982 (L:=M) I (tagged998 (L:=M) I A P J) (z₀ 0 i)
      (fun j z => (∑ k : Fin N, prefix1166 (M:=M) V i k.castSucc j * M.red j (σ (f k i z.1))) +
        mix1163 P M σ (prefix1166 (M:=M) V i) j (fun k => z.2 (k,i))) := by
  intro A J n₀ x₀ B z₀ i
  let Y := fun j : M.ι => X × (J → alphabet998 M P j)
  let x := fun (k : Fin N) i (j : M.ι) (z : Y j) => M.red j (σ (f k i z.1))
  let w := fun (k : Fin (N+1)) (t : D) (j : M.ι) (z : Y j) => M.red j (n₀ k t j z)
  have hn (k : Fin (N+1)) (t : D) :
      lifts982 (L:=M) I (tagged998 (L:=M) I A P J) (n₀ k t) (w k t) :=
    lifts998 (L:=M) I A P F σ (k,t) false
  have hx (k : Fin N) (t : D) :
      lifts982 (L:=M) I (tagged998 (L:=M) I A P J) (x₀ k t)
        (fun j z => x k t j z + w k.castSucc t j z) :=
    plus982 (L:=M) I _ (lift1017 (L:=M) I A P σ (fun _ => (id : X → X)) J (f k t)
      (Eventually.of_forall fun _ => fun _ _ h => congrArg (f k t) (h le_rfl)) (hf k t))
      (hn k.castSucc t)
  have hm (k : Fin N) (t b : D) : ∀ᶠ m in M.u, B k m t b ∈ (M.lab m).O := by
    by_cases he : t = b
    · subst t
      simpa only [B,Matrix.diagonal_apply_eq] using hV k.succ b
    · refine Eventually.of_forall fun m => ?_
      rw [show B k m t b = 0 from Matrix.diagonal_apply_ne (fun b => V k.succ b m) he]
      exact zero_mem _
  have hz := lifted983 (L:=M) I (tagged998 (L:=M) I A P J) x₀ (n₀ (Fin.last N)) B
    (fun k t j z => x k t j z + w k.castSucc t j z) (w (Fin.last N))
    hx (hn (Fin.last N)) hm 0 i
  unfold lifts982 at hz ⊢
  filter_upwards [hz] with j hj
  refine ⟨hj.1,fun z => ⟨(hj.2 z).1,(hj.2 z).2.trans ?_⟩⟩
  exact unroll1166 (M:=M) (X:=Y) V x w i j z

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inside1166
#print axioms Erdos366.Skeleton.Neutral.prefixScale1166
#print axioms Erdos366.Skeleton.Neutral.liftMix1166
