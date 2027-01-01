import AT76Budget

namespace Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {R : α → Type} [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]

def enlarge (Γ : Ctx T P) (C : ∀ i, Env (R i)) (c : ∀ i, Body (T.lab i) (P i × R i))
    (h : Sep Γ c) : Ctx T (fun i => P i × R i) :=
  ⟨fun i => (Γ.A i).prod (C i),fun i => (Γ.b i).comap Prod.fst + c i,h⟩

theorem no_change {S : Raw T G} (hx : Γ.Supplies S x) :
    Margin Γ (Γ.att S x) (fun _ => Prod.fst) 0 := by
  refine ⟨le_rfl,?_⟩
  intro R _ _ C c h k
  let E := enlarge Γ C c h
  let F := enlarge (Γ.att S x) C _ k
  have a : Γ.Ext E (fun _ => Prod.fst) :=
    ⟨.of_forall fun _ => Env.local_fst,.of_forall fun _ => ⟨_,rfl⟩⟩
  have iso : (E.att S (fun i z => x i z.1)).Iso F (fun _ => Internal.swap3 ..) := by
    refine ⟨.of_forall fun _ _ _ _ => and_right_comm,?_⟩
    filter_upwards with i
    simp only [F,E,enlarge,Ctx.att_b,moved,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..
  have eq : F.price - E.price = (Γ.att S x).price - Γ.price := by
    exact (congrArg (· - E.price) iso.price).trans
      ((sub_eq_zero.mp (hx.ext a).inc).trans (sub_eq_zero.mp hx.inc).symm)
  change |(F.price - (Γ.att S x).price) - (E.price - Γ.price)| ≤ 0
  rw [sub_sub_sub_comm,eq,sub_self,abs_zero]

theorem exact_chain {b : Asymptotic u} (p : FreePath Γ Δ j b) : Margin Γ Δ j 0 := by
  induction p with
  | start =>
    refine ⟨le_rfl,?_⟩
    intro R _ _ C c _ _
    have eq : moved (T := T) (fun _ => id) c = c := by
      funext i
      exact Body.comap_id _
    rw [eq,sub_self,abs_zero]
  | @push Q G _ _ _ _ Δ j b S x h g ih =>
    refine ⟨le_rfl,?_⟩
    intro R _ _ C c a k
    let c' := moved (T := T) j c
    have z : moved (T := T) (fun i => j i ∘ Prod.fst) c =
        moved (T := T) (fun _ => Prod.fst) (P := Q)
          (Q := fun i => Q i × S.Y i) c' := by
      funext i
      unfold c' moved
      rw [Body.comap_comap]; rfl
    rw [z] at k ⊢
    have hc : Sep Δ c' := by
      filter_upwards [a,(extends_free h).more,Δ.sep] with i ai bi di
      obtain ⟨d,hd⟩ := bi
      let w := fun z : Q i × R i => (j i z.1,z.2)
      change ((Δ.b i).comap Prod.fst + (c i).comap w).Sep
      refine ((di.encodes_comap Prod.fst).add_right _).pair ?_
      rw [hd,Body.comap_add,add_right_comm,Body.comap_comap]
      have h' := (ai.encodes_comap w).mono (g := Prod.snd)
        (fun _ _ e => (Prod.mk.inj e).2)
      rw [Body.comap_add,Body.comap_comap] at h'
      exact h'.add_right _
    have r := sub_eq_zero.mp (abs_nonpos_iff.mp ((no_change g).2 C c' hc k))
    rw [r]
    exact ih.2 C c a hc

end
end Erdos366.TapPrice
