import SK1316End
import SK1250End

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

variable (R : J → Read C A₀) (z : J → Asymptotic u)
def upper1317 : Prop :=
  ∀ j {H : ι → Type} [∀ k, Finite (H k)] [∀ k, Nonempty (H k)]
    {Δ : ProbeCalculus.Internal.Ctx C H} {f : ∀ k, H k → D k},
    Γ.Ext Δ f → ∀ W : Read C A₀,
    let q := fun k h => p k (f k h)
    amount1247 (attach1247 (B j) Δ q) (fun k y => q k y.1) W -
      amount1247 Δ q (W ⊔ R j) ≤ z j


omit [Fintype J] in
theorem fromTwo1317 (e : J → ℝ) (h : changes1250 B Γ p R z e) :
    upper1317 B Γ p R (fun i => z i + Asymptotic.const u (e i)) := by
  intro i H _ _ Δ f hd W q
  obtain ⟨δ,hδ,ht⟩ := h i hd W
  exact ht.le.trans (add_le_add le_rfl (Asymptotic.const_le.mpr ((le_abs_self _).trans hδ)))

theorem batch1317 {J : Type} [Fintype J] {N : J → ι → Type} [∀ j k, Finite (N j k)]
    [∀ j k, Nonempty (N j k)] (B : ∀ j, Fresh1247 C X (N j))
    (R : J → Read C A₀) (z : J → Asymptotic u) (W : Read C A₀)
    (h : upper1317 B Γ p R z) :
    amount1247 (attach1247 (joined1248 B) Γ p) (fun k x => p k x.1) W -
      amount1247 Γ p (W ⊔ univ.sup R) ≤ ∑ j, z j := by
  cases isEmpty_or_nonempty J with
  | inl hi =>
    rw [empty1248]
    simp
  | inr hn =>
    let i := Classical.choice hn
    let B' := fun j : {j // j ≠ i} => B j.val
    let R' := fun j : {j // j ≠ i} => R j.val
    let z' := fun j : {j // j ≠ i} => z j.val
    have h' : upper1317 B' Γ p R' z' :=
      fun j {_} _ _ {_} {_} hf U => h j.val hf U
    have hs := h i (extension1247 (joined1248 B') Γ p) W
    have ht := batch1317 B' R' z' (W ⊔ R i) h'
    rw [remove1249 B Γ p i W,← union1250 R i W,Fintype.sum_eq_add_sum_subtype_ne z i]
    exact (sub_add_sub_cancel _ _ _).ge.trans (add_le_add hs ht)
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x:=i) (fun h => h rfl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upper1317
#print axioms Erdos366.Skeleton.Neutral.fromTwo1317
#print axioms Erdos366.Skeleton.Neutral.batch1317
