import SK1166Steps
import SK1027End
import SK1166Multi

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

def wire1166 (i : D) (k : M.ι) (z : X k) :=
  ∑ j : Fin N, u i j.castSucc k * x j i k z

omit [WindowLaws M] [Fintype D] [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem typed1166 (hx : ∀ j i, ∀ᶠ k in M.U, (A k).Typed I (x j i k)) (i : D) :
    ∀ᶠ k in M.U, (A k).Typed I (wire1166 x u i k) := by
  filter_upwards [eventually_all.mpr (fun j => hx j i)] with k hk
  intro z y h
  exact sum_congr rfl fun j _ => congrArg (_ * ·) (hk j h)

def capList1166 (I : Sector) (A : ∀ k, Env (X k)) : Read M.series A :=
  univ.sup (fun i => (M.win I .id 0 (cur i).cap).read (wire1166 x u i))

def need1166 (I : Sector) (A : ∀ k, Env (X k)) : Read M.series A :=
  univ.sup fun j => demand944 (Cut.full I) A (x j)
    (fun i => band1166 (fun k => edge k i) j ((cur i).level j.castSucc))

def pay1166 (I : Sector) (N m : ℕ) (B : ℝ) := N * (m * (I.mass * rate1166 N B))

/- Each lower channel is recovered in the same world. Only the defects
are summed. The original signals need not be independent. -/
theorem joined1166
    (h : ∀ i, Margins1166 (cur i) (port i) (fun k => edge k i) S B)
    (hx : ∀ j i, ∀ᶠ k in M.U, (A k).Typed I (x j i k))
    (hu : ∀ i j, M.Val (u i j) ((cur i).slope j))
    (ha : Γ.Assigns A π₀) (t : Fin N → ℝ) (ht : ∀ j i, (port i).level j = t j)
    (hv : ∀ j i, Γ.At (fun _ => up (t j)) (fun k z => x j i k (π₀ k z))) :
    Γ.eval (need1166 cur edge x I A) π₀ ≤ Γ.eval (capList1166 cur x u I A) π₀ +
      Asymptotic.const M.U (pay1166 I N (Fintype.card D) B / S) := by
  obtain ⟨R,hr,hfree⟩ := join1027 ha (fun j => up (t j)) x hv
  let P := fun j i => kept1166 (cur i) (port i) (fun k => edge k i) j
  let F := fun j : Fin N => fun i => band1166 (fun k => edge k i) j ((cur i).level j.castSucc)
  let e := Asymptotic.const M.U (I.mass * (rate1166 N B / S))
  have hb (j : Fin N) :
      (demand944 (Cut.full I) A (x j) (F j)).UB
        (demand944 (Cut.full I) A (x j) (P j)) (∑ _i : D, e) := by
    exact Read.ub_finset_sup fun i _ =>
      (Probe.read_ub (hx j i) _ _).weaken (bill1166 M I (h i) j)
  let Y := univ.sup fun j => demand944 (Cut.full I) A (x j) (P j)
  have hc : Y ≤ R ⊔ capList1166 cur x u I A := by
    refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨hr₀,hz₀⟩ := sees_sup.mp hz
    refine sees_finset_sup.mpr ⟨hz.assigns,fun j _ =>
      (sees944 (Cut.full I) A _ (hx j) (P j) W z).mpr ⟨hz.assigns,fun i => ?_⟩⟩
    have hsum := ((sees_read (typed1166 x u hx i)).mp
      ((sees_finset_sup.mp hz₀).2 i (mem_univ i))).2
    refine pull1166 (h i).cv (h i).pv (h i).pos
      (fun a k w => x a i k (z k w)) (fun a => u i a.castSucc)
      (fun a => by rw [(h i).same]; exact hu _ _) (fun a => hz.assigns.typed (hx a i))
      (fun a => ?_) ?_ j
    · rw [ht]
      exact (sees_tap.mp (hr₀.mono (hr a i))).2
    · rw [M.view_full]
      have he : (∑ a : Fin N, fun k w => u i a.castSucc k * x a i k (z k w)) =
          (fun k w => wire1166 x u i k (z k w)) := by
        funext k w
        simp [wire1166]
      rw [he]
      exact hsum
  have hub : (need1166 cur edge x I A).UB Y (∑ _j : Fin N, ∑ _i : D, e) :=
    Read.ub_finset_sup fun j _ => hb j
  have hb' : ProbeCalculus.Internal.Read.UB (L:=M.series) (A:=A)
      (need1166 cur edge x I A) (R ⊔ capList1166 cur x u I A) (∑ _j : Fin N, ∑ _i : D, e) :=
    hub.mono le_rfl hc
  have heq : (∑ _j : Fin N, ∑ _i : D, e) =
      Asymptotic.const M.U (pay1166 I N (Fintype.card D) B / S) := by
    simp only [pay1166,e,Finset.sum_const,card_univ,Fintype.card_fin,
      mul_div_assoc,← map_nsmul]
    simp only [nsmul_eq_mul]
  have hh := hb' ha
  exact hh.trans_eq (congrArg₂ (· + ·) (hfree (capList1166 cur x u I A)) heq)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.wire1166
#print axioms Erdos366.Skeleton.Neutral.typed1166
#print axioms Erdos366.Skeleton.Neutral.capList1166
#print axioms Erdos366.Skeleton.Neutral.need1166
#print axioms Erdos366.Skeleton.Neutral.pay1166
#print axioms Erdos366.Skeleton.Neutral.joined1166
