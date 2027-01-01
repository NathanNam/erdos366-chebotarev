import SK1356End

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

open Sensor Profile ProbeCalculus.Internal.Ctx


theorem restore1357 {a : ℝ} (i : Ordinary1178 Q) :
    up (site1257 Q (a:=a) S c i - (a+S)) + up c = base1274 Q (a:=a) S 0 i := by
  rw [← up_add,base1274,floor1273,sub_add_eq_add_sub]
  unfold site1257
  rw [raise1356]

set_option maxHeartbeats 3800000
theorem taps1357 (α₁ β₁ s : Ordinary1178 Q → ℝ) (f g e : Ordinary1178 Q → M.I → M.B)
    (j : M.ι) :
    let R := ordinary1253 P₀ M ι₀ U (band1178 Q) (oldTop1256 Q) a (fun _ => off) α₁ β₁
      s (readOff1256 Q pp M) S (site1257 Q (a:=a) S c) f g e
    (((joined1248 R).taps j).comap
      (Prod.snd : whole1273 Q pp U (alphabet998 M P₀ j) → _)).shift (up c) =
    Body.view (M.series.lab j) (noises1273 Q pp U (alphabet998 M P₀ j) S 0 off) := by
  intro R
  simp only [joined1248, noises1273, Body.comap_sum, Body.sum_shift, Body.view_join]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [R,ordinary1253,sensor1251]
  rw [Body.comap_comap, Body.comap_shift, Body.shift_shift, restore1357, Body.comap_add,
    Body.add_shift, Body.view_sup,Body.view_join]
  apply congrArg₂ (· + ·)
  · simp only [localTaps1218,Body.comap_sum,Body.sum_shift]
    refine sum_congr rfl fun l _ => ?_
    rw [Body.comap_comap,Body.comap_comap,Body.comap_tap,Body.shift_tap,base1274,← up_add]
    rfl
  · unfold terminalTap1218
    erw [Fin.sum_univ_one]
    simp only [Body.comap_tap,Body.shift_tap,
      beam1253, terminal1201,up_zero,zero_add]
    rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restore1357
#print axioms Erdos366.Skeleton.Neutral.taps1357
