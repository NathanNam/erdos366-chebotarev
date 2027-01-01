import SK1166Join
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
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
variable {N : ℕ} {S B r : ℝ}
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ} [WindowLaws M] {I : Sector}
    {c : Sensor.Curve N} {p : Sensor.Port N} {l : Fin (N+1) → ℝ}
open WindowPrice.Mux.Schedule.Run

variable {D : Type} [Fintype D] {X T₀ : M.ι → Type}
    [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx M.series T₀}
    {π₀ : ∀ j, T₀ j → X j}
    (cur : D → Sensor.Curve N) (port : D → Sensor.Port N)
    (edge : Fin (N+1) → D → ℝ)
    (x : Fin N → D → ∀ k, X k → M.R k)
    (u : D → Fin (N+1) → ∀ k, M.R k)
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (P : Finset Nat.Primes)
    (σ : F →+* M.B)
open ProbeCalculus.Internal.Ctx
set_option maxHeartbeats 24000000
set_option maxRecDepth 97000

theorem profile1166
    (h : ∀ i, Margins1166 (cur i) (port i) (fun k => edge k i) S B)
    (hx : ∀ j i, ∀ᶠ k in M.U, (A k).Typed I (x j i k))
    (hu : ∀ i j, M.Val (u i j) ((cur i).slope j))
    (t : Fin N → ℝ) (ht : ∀ j i, (port i).level j = t j)
    (hp : v.resPrime ∈ P)
    (H s : ℝ) (hs : 0 ≤ s) (level : Fin (N+1) × D → ℝ)
    (hh : ∀ i j, (cur i).level j = level (j,i) + s)
    (hH : ∀ i, (cur i).H = H+s) (hlt : ∀ i j, (cur i).level j < (cur i).H)
    (hv : ∀ j i, (Γ.shift (fun _ => up s)).At
      (fun _ => up (t j)) (fun k z => x j i k (π₀ k z)))
    (ha : (Γ.shift (fun _ => up s)).Assigns A π₀)
    (v₀ : D → M.I → M.B)
    (hd : ∀ i, ∀ᶠ m in M.u, (M.lab m).av (v₀ i m) = exp (-((cur i).Q / M.b m)))
    (z : D → ∀ j, X j × flat1166 P M N D j → M.B)
    (hz : ∀ i, lifts982 (L:=M) I (fun j => (A j).prod (freshEnv1166 I P M N D j))
      (z i) (fun j y => wire1166 x u i j y.1 + mix1163 P M σ (u i) j (fun k => y.2 (k,i)))) :
    let q := fun j => ∑ i, (finite991 (M.series.lab j)
      (fun y : T₀ j × flat1166 P M N D j => v₀ i j.1 * z i j (π₀ j y.1,y.2))
      (last999 (M.b j.1))).atSite (up H)
    let Δ := Γ.shift (fun _ => up s)
    Asymptotic.const M.U (-(pay1166 I N (Fintype.card D) B / S)) ≤
      (rawBill1009 M.series I (alphabet998 M P) level Γ.b q Γ.A - Γ.price) -
        (tapBill986 M.U I (alphabet998 M P) level + ∑ i, toll M I (cur i).resid) -
        Δ.eval (need1166 cur edge x I A) π₀ := by
  intro q Δ
  have hw := joined1166 cur port edge x u h hx hu ha t ht hv
  have hm := multi1166 I P M σ cur u hp (fun i => (h i).cv) hlt hu
    (wire1166 x u) (typed1166 x u hx) ha
  let Y := alphabet998 M P
  let Z := fun k => (A k).prod (freshEnv1166 I P M N D k)
  let g := fun i => M.win I .id 0 (cur i).full
  let mix := fun i j (y : X j × flat1166 P M N D j) =>
    wire1166 x u i j y.1 + mix1163 P M σ (u i) j (fun k => y.2 (k,i))
  have hre : (univ.sup fun i => (g i).read (mix i) : Read M.series Z) =
      univ.sup fun i => (M.win I .id 0 (fun r => max 0 (H+s - (cur i).Q/r))).read
        (fun j y => M.red j (z i j y)) := by
    refine Finset.sup_congr rfl fun i _ => ?_
    have hty : ∀ᶠ j in M.U, (Z j).Typed I (fun y => M.red j (z i j y)) :=
      (hz i).mono fun j h₁ _ _ eq => congrArg (M.red j) (h₁.1 eq)
    have he : ∀ᶠ j in M.U, (fun y => M.red j (z i j y)) = mix i j :=
      (hz i).mono fun j h₁ => funext fun y => (h₁.2 y).2
    rw [Probe.read_congr hty he]
    have hc : (cur i).full = fun r => max 0 (H+s - (cur i).Q/r) := by
      funext r
      rw [Sensor.Curve.full,hH]
    unfold g
    rw [hc]
  have hlev (w : Fin (N+1) × D) : 0 ≤ level w + s := by
    obtain ⟨j,i⟩ := w
    rw [← hh i j]
    exact (h _).cv.level _
  have he := sensorPower1166 I Y level H hs ha hlev (fun i => (cur i).Q)
    (fun i => (h i).cv.Q) v₀ hd z (fun i => (hz i).mono fun j he =>
      ⟨he.1,fun y => (he.2 y).1⟩)
  let R := noise986 M.series I Y (fun j => level j + s)
  let zread : Read M.series Z := univ.sup fun i => (M.win I .id 0 (fun r => max 0 (H+s - (cur i).Q/r))).read
        (fun j y => M.red j (z i j y))
  let score := (Δ.prod (base M.series (freshEnv1166 I P M N D))).eval
    (R.right A ⊔ zread) (ProbeCalculus.Internal.grid π₀ (fun _ => id))
  change score - R.cost = _ at he
  change Δ.eval (capList1166 cur x u I A) π₀ + (noise986 M.series I Y
    (fun j : Fin (N+1) × D => (cur j.2).level j.1)).cost + (∑ i, toll M I (cur i).resid) ≤
    (Δ.prod (base M.series (freshEnv1166 I P M N D))).eval
      ((noise986 M.series I Y (fun j : Fin (N+1) × D => (cur j.2).level j.1)).right A ⊔
      (univ.sup fun i => (g i).read (mix i) : Read M.series Z))
      (ProbeCalculus.Internal.grid π₀ (fun _ => id)) at hm
  have hlev' : (fun j : Fin (N+1) × D => (cur j.2).level j.1) =
      fun j => level j + s := funext fun j => hh _ _
  rw [hlev',hre] at hm
  change Δ.eval (capList1166 cur x u I A) π₀ + R.cost + (∑ i, toll M I (cur i).resid) ≤ score at hm
  rw [map_neg,sub_add_eq_sub_sub,← he]
  rw [le_sub_iff_add_le,neg_add_eq_sub,le_sub_iff_add_le,le_sub_iff_add_le,add_right_comm]
  exact (add_le_add (add_le_add (sub_le_iff_le_add.mpr hw) le_rfl) le_rfl).trans hm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.profile1166
