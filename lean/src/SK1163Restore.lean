import SK1163Mix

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
variable {N : ℕ} (c : Sensor.Curve N)

open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
set_option maxHeartbeats 22000000
variable (u : Fin (N+1) → ∀ k, M.R k)
  {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
  {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
  {p₀ : ∀ k, D k → X k}

/-- Spectral 3777–89 at the profile level, in an arbitrary extending
context on the left. The right factor is the paper's finite alphabet. -/
theorem restore1163 (hp : v.resPrime ∈ P₀) (hc : c.Valid)
    (ht : ∀ j, c.level j < c.H) (hu : ∀ j, M.Val (u j) (c.slope j))
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (ha : Γ.Assigns A₀ p₀) :
    let B := env1163 I P₀ M N
    let y := mix1163 P₀ M ι₀ u
    let m := fun k (z : X k × vec1163 P₀ M N k) => x k z.1 + y k z.2
    let b := base1163 I P₀ M c
    let f := M.win I .id 0 c.cap
    let g := M.win I .id 0 c.full
    let R := b.right A₀ ⊔ g.read m
    (Γ.prod (base M.series B)).eval R (ProbeCalculus.Internal.grid p₀ (fun _ => id)) =
      Γ.eval (f.read x : Read M.series A₀) p₀ + b.cost + toll M I c.resid := by
  intro B y m b f g R
  let Z := fun k => (A₀ k).prod (B k)
  have hy := typeMix1163 I P₀ M ι₀ u
  have hm : ∀ᶠ k in M.U, (Z k).Typed I (m k) := by
    filter_upwards [hx,hy] with k h₁ h₂
    exact fun _ _ e => congrArg₂ (· + ·) (h₁ e.1) (h₂ e.2)
  have hb := assigns_base M.series B
  have hfg : f ≤ g := M.win_mono hc.radial_cap hc.radial_full (fun r _ => c.cap_le_full r)
  have hf : (f.read x : Read M.series A₀).left B ≤ R := by
    refine Read.le_iff.mpr fun W z h => sees_left.mpr ⟨h.assigns,?_⟩
    obtain ⟨h₁,h₂⟩ := sees_sup.mp h
    have hz := (sees_right.mp h₁).2
    refine (sees_read hx).mpr ⟨(assigns_prod.mp h.assigns).1,?_⟩
    exact (has_add_right (capNoise1163 I P₀ M ι₀ c u hc hu hz)).mp
      (((sees_read hm).mp h₂).2.mono hfg)
  have hrec : (alone1163 I P₀ M ι₀ c u).right A₀ ≤
      R ⊔ (g.read x : Read M.series A₀).left B := by
    refine Read.le_iff.mpr fun W z h => sees_right.mpr ⟨h.assigns,?_⟩
    obtain ⟨h₁,h₂⟩ := sees_sup.mp h
    obtain ⟨h₃,h₄⟩ := sees_sup.mp h₁
    have h₀ := (sees_right.mp h₃).2
    refine sees_sup.mpr ⟨h₀, (sees_read hy).mpr ⟨h₀.assigns,?_⟩⟩
    exact (has_add_left ((sees_read hx).mp (sees_left.mp h₂).2).2).mp
      ((sees_read hm).mp h₄).2
  have hupp : (b.right A₀ ⊔ f.read m) ≤ (f.read x : Read M.series A₀).prod b := by
    refine Read.le_iff.mpr fun W z h => ?_
    obtain ⟨h₁,h₂⟩ := sees_prod.mp h
    refine sees_sup.mpr ⟨sees_right.mpr ⟨h.assigns,h₂⟩,(sees_read hm).mpr ⟨h.assigns,?_⟩⟩
    exact ((sees_read hx).mp h₁).2.add (capNoise1163 I P₀ M ι₀ c u hc hu h₂)
  have he : g.defect f = toll M I c.resid := by
    rw [Probe.defect_of_ge hfg]
    unfold g f
    rw [len_win _ _ hc.radial_full,len_win _ _ hc.radial_cap,
      toll_sub _ _ hc.radial_full hc.radial_cap]
    rfl
  refine le_antisymm ?_ ?_
  · have hU : R.UB ((f.read x : Read M.series A₀).prod b) (toll M I c.resid) :=
      (((Probe.read_ub hm g f).sup_left (b.right A₀)).mono le_rfl hupp).weaken he.le
    have hV : ProbeCalculus.Internal.Read.UB (L:=M.series) (A:=Z)
        R ((f.read x : Read M.series A₀).prod b) (toll M I c.resid) := hU
    have hW := hV (ha.prod hb)
    have heq : (Γ.prod (base M.series B)).eval ((f.read x : Read M.series A₀).prod b)
        (ProbeCalculus.Internal.grid p₀ (fun _ => id)) =
        Γ.eval (f.read x : Read M.series A₀) p₀ + b.cost := eval_prod ha hb _ _
    rw [heq] at hW
    exact hW
  · rw [add_assoc]
    refine le_trans (add_le_add le_rfl (actualNoise1163 I P₀ M ι₀ c u hp hc ht hu)) ?_
    exact eval_decouple' ha hb hf (g.read x) hrec


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restore1163
