import SK1249End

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


open Finset Asymptotic ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X D Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A₀ : ∀ k, Env (X k)}

variable {J : Type} [Fintype J] {N : J → ι → Type} [∀ j k, Finite (N j k)]
    [∀ j k, Nonempty (N j k)] (B : ∀ j, Fresh1247 C X (N j))
    (Γ : ProbeCalculus.Internal.Ctx C D) (p : ∀ k, D k → X k)

variable (R : J → Read C A₀) (z : J → Asymptotic u) (e : J → ℝ)
def changes1250 : Prop :=
  ∀ j {H : ι → Type} [∀ k, Finite (H k)] [∀ k, Nonempty (H k)]
    {Δ : ProbeCalculus.Internal.Ctx C H} {f : ∀ k, H k → D k},
    Γ.Ext Δ f → ∀ W : Read C A₀,
    let q := fun k h => p k (f k h)
    ∃ δ : ℝ, |δ| ≤ e j ∧
      amount1247 (attach1247 (B j) Δ q) (fun k y => q k y.1) W -
      amount1247 Δ q (W ⊔ R j) = z j + Asymptotic.const u δ

theorem union1250 (i : J) (W : Read C A₀) :
    (W ⊔ R i) ⊔ (univ.sup fun j : {j // j ≠ i} => R j.val) = W ⊔ univ.sup R := by
  rw [sup_assoc]
  refine congrArg (W ⊔ ·) (le_antisymm
    (sup_le (Finset.le_sup (mem_univ i))
      (Finset.sup_le fun j _ => Finset.le_sup (mem_univ j.val)))
    (Finset.sup_le fun j _ => ?_))
  by_cases h : j = i
  · rw [h]
    exact le_sup_left
  exact le_sup_of_le_right (Finset.le_sup (f:=fun j : {j // j ≠ i} => R j.val) (mem_univ ⟨j,h⟩))

theorem batch1250 {J : Type} [Fintype J] {N : J → ι → Type} [∀ j k, Finite (N j k)]
    [∀ j k, Nonempty (N j k)] (B : ∀ j, Fresh1247 C X (N j))
    (R : J → Read C A₀) (z : J → Asymptotic u) (e : J → ℝ) (W : Read C A₀) (h : changes1250 B Γ p R z e) :
    ∃ δ : ℝ, |δ| ≤ ∑ j, e j ∧
      amount1247 (attach1247 (joined1248 B) Γ p) (fun k x => p k x.1) W -
      amount1247 Γ p (W ⊔ univ.sup R) = (∑ j, z j) + Asymptotic.const u δ := by
  cases isEmpty_or_nonempty J with
  | inl hi =>
    refine ⟨0,?_,?_⟩
    · simp
    rw [empty1248]
    simp
  | inr hn =>
    let i := Classical.choice hn
    let B' := fun j : {j // j ≠ i} => B j.val
    let R' := fun j : {j // j ≠ i} => R j.val
    let z' := fun j : {j // j ≠ i} => z j.val
    let e' := fun j : {j // j ≠ i} => e j.val
    have h' : changes1250 B' Γ p R' z' e' :=
      fun j {_} _ _ {_} {_} hf U => h j.val hf U
    obtain ⟨s,hs,es⟩ := h i (extension1247 (joined1248 B') Γ p) W
    obtain ⟨t,ht,et⟩ := batch1250 B' R' z' e' (W ⊔ R i) h'
    refine ⟨s+t,?_,?_⟩
    · rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
      exact (abs_add_le s t).trans (add_le_add hs ht)
    rw [remove1249 B Γ p i W,← union1250 R i W,Fintype.sum_eq_add_sum_subtype_ne z i,map_add]
    exact (sub_add_sub_cancel _ _ _).symm.trans
      ((congrArg₂ (· + ·) es et).trans (add_add_add_comm ..))
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x:=i) (fun h => h rfl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.changes1250
#print axioms Erdos366.Skeleton.Neutral.union1250
#print axioms Erdos366.Skeleton.Neutral.batch1250
