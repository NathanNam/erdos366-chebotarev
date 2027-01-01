import BK78Route
namespace Erdos366.JointGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.TapPrice Erdos366.BinaryGate Erdos366.RecursiveGate
variable {V : Type} [Fintype V] {P Q : V → α → Type}
    [∀ v i, Finite (P v i)] [∀ v i, Nonempty (P v i)]
    [∀ v i, Finite (Q v i)] [∀ v i, Nonempty (Q v i)]
    {Γ : ∀ v, Ctx T (P v)} {Δ : ∀ v, Ctx T (Q v)}
    {l : ∀ v i, Q v i → P v i} {b : V → Asymptotic u}

theorem cut_pi (Γ : ∀ v, Ctx T (P v)) (v : V) :
    ((Γ v).prod (Ctx.pi (C := fun w : {w // w ≠ v} => P w) (fun w => Γ w))).Iso
      (Ctx.pi Γ) (fun i => Equiv.piSplitAt v (fun w => P w i)) := by
  refine ⟨.of_forall fun _ J x y => ?_,.of_forall fun i => ?_⟩
  · refine ⟨fun h => ⟨h v,fun w => h w⟩,fun h w => ?_⟩
    by_cases e : w = v
    · subst w
      exact h.1
    · exact h.2 ⟨w,e⟩
  · simp only [Ctx.prod_b,Ctx.pi_b,Body.comap_add,Body.comap_comap,Body.comap_sum]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v]
    rfl

/-- A finite family of independent paths shares one supplied extension,
with the exact sum of the seed charges and the original projections. -/
theorem gather (p : ∀ v, FreePath (Γ v) (Δ v) (l v) (b v)) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (j : ∀ i, A i → ∀ v, P v i) (e : ∀ i, A i ≃ (∀ v, Q v i)),
      FreePath (Ctx.pi Γ) Λ j (∑ v, b v) ∧ (Ctx.pi Δ).Iso Λ e ∧
      ∀ i w v, j i w v = l v i (e i w v) := by
  induction hv : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases isEmpty_or_nonempty V with
    | inl he =>
      rw [Fintype.sum_empty]
      let e (i : α) : (∀ v, P v i) ≃ (∀ v, Q v i) :=
        ⟨fun _ v => isEmptyElim v,fun _ v => isEmptyElim v,
          fun _ => funext fun v => isEmptyElim v,fun _ => funext fun v => isEmptyElim v⟩
      refine ⟨_,_,_,_,fun _ => id,e,.start,?_,fun _ _ v => isEmptyElim v⟩
      refine ⟨.of_forall fun _ _ _ _ => ?_,.of_forall fun i => ?_⟩
      · exact ⟨fun _ v => isEmptyElim v,fun _ v => isEmptyElim v⟩
      · simp only [Ctx.pi_b,Fintype.sum_empty,Body.comap_zero]
    | inr hn =>
      let v := Classical.choice hn
      obtain ⟨A,_,_,Λ,j,e,q,a,t⟩ :=
        ih _ (hv ▸ Fintype.card_subtype_lt (x := v) (not_not.mpr rfl))
          (V := {w // w ≠ v}) (P := fun w => P w) (Q := fun w => Q w)
          (Γ := fun w => Γ w) (Δ := fun w => Δ w)
          (l := fun w => l w) (b := fun w => b w) (fun w => p w) rfl
      obtain ⟨D,_,_,Ω,k,f,r,s,m⟩ := together (p v) q
      obtain ⟨R,_,_,Ψ,h,g,u₀,u₁,u₂⟩ := lift_path r (cut_pi Γ v)
      have e₀ := (paired (Δ v).iso_refl a).trans (s.trans u₁)
      have e₁ := (cut_pi Δ v).symm.trans e₀
      rw [Fintype.sum_eq_add_sum_subtype_ne b v]
      refine ⟨_,_,_,_,_,_,u₀,e₁,?_⟩
      intro i w
      apply funext_iff.mp
      apply (Equiv.piSplitAt v (fun w => P w i)).injective
      rw [u₂,m]
      have z := (Equiv.piSplitAt v (fun w => Q w i)).apply_symm_apply
        ((f i (g i w)).1,e i (f i (g i w)).2)
      generalize eq : (Equiv.piSplitAt v (fun w => Q w i)).symm
        ((f i (g i w)).1,e i (f i (g i w)).2) = y at z
      change (_, _) = Equiv.piSplitAt v (fun w => P w i)
        (fun a => l a i ((Equiv.piSplitAt v (fun w => Q w i)).symm
          ((f i (g i w)).1,e i (f i (g i w)).2) a))
      rw [eq]
      apply Prod.ext
      · exact congrArg (l v i) (congrArg Prod.fst z).symm
      · funext a
        exact (t i _ a).trans (congrArg (l a i) (congrArg (fun x => x.2 a) z).symm)

end
end Erdos366.JointGate
