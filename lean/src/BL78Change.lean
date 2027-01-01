import BL78Bundle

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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.CascadeGate
variable {β δ : Type} {I : Sector} {t : Tree β δ} {W : World T}
    {G D : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (D i)] [∀ i, AddCommGroup (D i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {r : δ → ∀ i, D i →+ D i →+ D i}
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}

/-- A run requires literal leaf values. Only at a leaf is the root
itself changed. At an internal root we keep exactly the old output. -/
def reset {X : Type*} (x : β → X) (y : X) : Tree β δ → X
  | .leaf _ b => x b
  | .node _ _ _ _ => y

theorem change_run {x x' : β → W.Val G} {y : W.Val G}
    (a : Realizes W I m x t y) (e : ∀ᶠ i in u, ∀ b, x b i = x' b i) :
    Realizes W I m x' t (reset x' y t) ∧ ∀ᶠ i in u, y i = reset x' y t i := by
  induction t generalizing y with
  | leaf B b =>
    change y = x b at a
    subst y
    exact ⟨rfl,e.mono fun _ h => h b⟩
  | node J k l s L R =>
    obtain ⟨v,w,p,q,f⟩ := a
    obtain ⟨hp,ep⟩ := L p
    obtain ⟨hq,eq⟩ := R q
    refine ⟨⟨_,_,hp,hq,f.1,?_⟩,.of_forall fun _ => rfl⟩
    intro h
    obtain ⟨c,hc⟩ := f.2 h
    refine ⟨c,hc.congr ?_⟩
    filter_upwards [ep,eq] with i hi hj
    funext z
    exact congrArg (· - y i z) (congrArg₂ (fun v w => m k i v w)
      (congrFun hi z) (congrFun hj z))

theorem change_stable {x x' : β → ∀ i, P i → G i} {y : ∀ i, P i → G i}
    (a : Stable Γ I m x t y) (e : ∀ᶠ i in u, ∀ b, x b i = x' b i) :
    Stable Γ I m x' t (reset x' y t) ∧ ∀ᶠ i in u, y i = reset x' y t i := by
  have ev : ∀ᶠ i in u, y i = reset x' y t i := by
    cases t with
    | node => exact .of_forall fun _ => rfl
    | leaf B b =>
      have f := a.2 Γ.ext_refl
      filter_upwards [e] with i hi
      refine Eq.trans ?_ (hi b)
      funext w
      have hj : Function.Surjective (Internal.World.generic Γ i) :=
        (Internal.World.ofCtx Γ).root.proj.surj i
      obtain ⟨ω,rfl⟩ := hj w
      exact congrFun (congrFun (show port Γ y = port Γ (x b) from f) i) ω
  refine ⟨⟨⟨?_,a.1.2.congr ev⟩,?_⟩,ev⟩
  · filter_upwards [a.1.1,ev] with i hi he
    rw [← he]
    exact hi
  · intro Q _ _ Λ l p
    have h := change_run (x' := fun b => port Λ (pull x' l b)) (a.2 p)
      (e.mono fun i hi b => funext fun w => congrFun (hi b) (l i (Internal.World.generic Λ i w)))
    cases t <;> exact h.1

theorem map_stable {x : β → ∀ i, P i → G i} {y : ∀ i, P i → G i}
    (ho : Ordered I t) (ψ : ∀ i, G i →+ D i)
    (hψ : ∀ k i a b, ψ i (m k i a b) = r k i (ψ i a) (ψ i b))
    (a : Stable Γ I m x t y) :
    Stable Γ I r (fun b i w => ψ i (x b i w)) t (fun i w => ψ i (y i w)) := by
  refine ⟨⟨?_,a.1.2.map (fun i => ψ i)⟩,?_⟩
  · filter_upwards [a.1.1] with i hi
    intro w z h
    exact congrArg (ψ i) (hi h)
  · intro Q _ _ Λ l p
    exact map_run ho ψ hψ (a.2 p)

end
end Erdos366.JointGate
