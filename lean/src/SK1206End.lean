import SK1205End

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

theorem removeLids1206 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p) (ht : t.Valid)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j < t.H) (hu : M.Val u d)
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (ha₀ : Γ.Assigns A₀ p₀) :
    let B := env1203 (p:=p) P₀ M
    let y := mix1205 (p:=p) P₀ M ι₀ u
    let m := fun k (z : X k × space1203 (p:=p) P₀ M k) => x k z.1 + y k z.2
    let b := seeds1203 P₀ M a
    let g := M.win I .id 0 t.cap
    let R := b.right A₀ ⊔ g.read m
    (Γ.prod (base M.series B)).eval R (ProbeCalculus.Internal.grid p₀ (fun _ => id)) =
      Γ.eval (capped1204 (A₀:=A₀) M a d t hp x) p₀ + b.cost +
        ∑ j : ↥p, toll M j.val (listen (a j) d t.cap) := by
  intro B y m b g R
  let Z := fun k => (A₀ k).prod (B k)
  let F : Read M.series A₀ := capped1204 M a d t hp x
  let C := ∑ j : ↥p, toll M j.val (listen (a j) d t.cap)
  have hy := typed1205 P₀ M ι₀ hp u
  have hm : ∀ᶠ k in M.U, (Z k).Typed I (m k) := by
    filter_upwards [hx,hy] with k h₁ h₂
    exact fun _ _ e => congrArg₂ (· + ·) (h₁ e.1) (h₂ e.2)
  have hb₀ := assigns_base M.series B
  have hf : F.left B ≤ R := by
    refine Read.le_iff.mpr fun W z h => sees_left.mpr ⟨h.assigns,?_⟩
    obtain ⟨h₁,h₂⟩ := sees_sup.mp h
    have hz := (sees_right.mp h₁).2
    have hx' := (assigns_prod.mp h.assigns).1
    refine sees_finset_sup.mpr ⟨hx',fun j _ => ?_⟩
    have hf' := radial1204 ht.radial_cap (ha j) hu.nonneg
    have hg : M.view (focus1204 hp j) .id 0 (crop1204 t.cap (a j) d) ≤ g :=
      (M.view_le_win (c:=focus1204 hp j) hf').trans
      (M.win_mono hf' ht.radial_cap (fun _ _ => min_le_left ..))
    refine (sees_read hx).mpr ⟨hx',?_⟩
    exact (has_add_right (quiet1205 P₀ M ι₀ a d t hp u _ ht ha hu hz j)).mp
      (((sees_read hm).mp h₂).2.mono hg)
  have hrec : (ears1203 P₀ M ι₀ a d t).right A₀ ≤
      R ⊔ (g.read x : Read M.series A₀).left B := by
    refine Read.le_iff.mpr fun W z h => sees_right.mpr ⟨h.assigns,?_⟩
    obtain ⟨h₁,h₂⟩ := sees_sup.mp h
    obtain ⟨h₃,h₄⟩ := sees_sup.mp h₁
    have h₀ := (sees_right.mp h₃).2
    refine recover1205 P₀ M ι₀ a d t hp u _ ht ha hu h₀ ?_
    exact (has_add_left ((sees_read hx).mp (sees_left.mp h₂).2).2).mp
      ((sees_read hm).mp h₄).2
  have hupp : (b.right A₀ ⊔ capped1204 (A₀:=Z) M a d t hp m) ≤ F.prod b := by
    refine Read.le_iff.mpr fun W z h => ?_
    obtain ⟨h₁,h₂⟩ := sees_prod.mp h
    refine sees_sup.mpr ⟨sees_right.mpr ⟨h.assigns,h₂⟩,
      sees_finset_sup.mpr ⟨h.assigns,fun j hj => ?_⟩⟩
    refine (sees_read hm).mpr ⟨h.assigns,?_⟩
    exact ((sees_read hx).mp ((sees_finset_sup.mp h₁).2 j hj)).2.add
      (quiet1205 P₀ M ι₀ a d t hp u _ ht ha hu h₂ j)
  refine le_antisymm ?_ ?_
  · have hU : R.UB (F.prod b) C :=
      ((compare1204 M a d t hp m hne hm ht ha hu.nonneg).sup_left
        (b.right A₀)).mono le_rfl hupp
    have hV : ProbeCalculus.Internal.Read.UB (L:=M.series) (A:=Z) R (F.prod b) C := hU
    have hW := hV (ha₀.prod hb₀)
    have he : (Γ.prod (base M.series B)).eval (F.prod b)
        (ProbeCalculus.Internal.grid p₀ (fun _ => id)) = Γ.eval F p₀ + b.cost :=
      eval_prod ha₀ hb₀ _ _
    rw [he] at hW
    exact hW
  rw [add_assoc]
  refine le_trans (add_le_add le_rfl (bill1203 P₀ M ι₀ a d t hv ht ha hb hu.nonneg).symm.le) ?_
  exact eval_decouple' ha₀ hb₀ hf (g.read x) hrec

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.removeLids1206
