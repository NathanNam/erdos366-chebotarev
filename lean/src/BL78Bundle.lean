import BL78Gather
import BK78Finish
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
variable {V β δ : Type} [Fintype V] {G : V → α → Type}
    [∀ v i, Finite (G v i)] [∀ v i, AddCommGroup (G v i)]
    {I J : Sector} {W : World T} {t : Tree β δ}

abbrev Total (G : V → α → Type) (i : α) := ∀ v, G v i

def multiplyAt (m : ∀ v, δ → ∀ i, G v i →+ G v i →+ G v i)
    (k : δ) (i : α) : Total G i →+ Total G i →+ Total G i where
  toFun x := {
    toFun := fun y v => m v k i (x v) (y v)
    map_zero' := by funext v; simp
    map_add' := by intro y z; funext v; simp }
  map_zero' := by ext y v; simp
  map_add' x y := by ext z v; simp

theorem fragment_pi (j : J ≤ I) {x y : W.Val (Total G)}
    (a : ∀ v, Fragment W I J (fun i w => x i w v) (fun i w => y i w v)) :
    Fragment W I J x y := by
  refine ⟨World.typed_pi.mpr (fun v => (a v).1),fun h => ?_⟩
  choose c p using fun v => (a v).2 h
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddBelow
  refine ⟨d,(World.has_mask_pi (X := G) j (x-y)).mpr ?_⟩
  intro v
  exact (p v).mono (Erdos366.Nested.both_lower j
    (fun _ _ => by simpa only [temp_up] using (show d ≤ c v from hd (Set.mem_range_self v)))
    (fun _ _ => le_rfl))

variable {m : ∀ v, δ → ∀ i, G v i →+ G v i →+ G v i}

theorem realizes_pi (ho : Ordered I t) {x : β → W.Val (Total G)} {y : W.Val (Total G)}
    (a : ∀ v, Realizes W I (m v) (fun b i w => x b i w v) t (fun i w => y i w v)) :
    Realizes W I (multiplyAt m) x t y := by
  induction t generalizing y with
  | leaf B b =>
    change y = x b
    funext i w v
    have e : (fun j u => y j u v) = (fun j u => x b j u v) := a v
    exact congrFun (congrFun e i) w
  | node J k l r L R =>
    have h (v : V) : ∃ u z : W.Val (G v),
        Realizes W I (m v) (fun b i w => x b i w v) l u ∧
        Realizes W I (m v) (fun b i w => x b i w v) r z ∧
        Fragment W I J (mix W (m v k) u z) (fun i w => y i w v) := a v
    choose u z p q f using h
    exact ⟨fun i w v => u v i w,fun i w v => z v i w,
      L ho.2.2.1 p,R ho.2.2.2 q,fragment_pi ho.1 f⟩

theorem stable_pi {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {x : β → ∀ i, P i → Total G i} {y : ∀ i, P i → Total G i}
    (ho : Ordered I t)
    (a : ∀ v, Stable Γ I (m v) (fun b i w => x b i w v) t (fun i w => y i w v)) :
    Stable Γ I (multiplyAt m) x t y := by
  refine ⟨⟨?_,(Ctx.at_pi (X := G)).mpr fun v => (a v).1.2⟩,?_⟩
  · filter_upwards [eventually_all.mpr (fun v => (a v).1.1)] with i hi
    intro r s e
    exact funext fun v => hi v e
  · intro Q _ _ Λ j e
    exact realizes_pi ho (fun v => (a v).2 e)

/-- From separate supplied evaluations to a single supplied evaluation.
The input at v uses just the v-coordinate of the original words. -/
theorem persistent_product {P Q : V → α → Type}
    [∀ v i, Finite (P v i)] [∀ v i, Nonempty (P v i)]
    [∀ v i, Finite (Q v i)] [∀ v i, Nonempty (Q v i)]
    {Γ : ∀ v, Ctx T (P v)} {Δ : ∀ v, Ctx T (Q v)}
    {l : ∀ v i, Q v i → P v i} {b : V → Asymptotic u}
    {x : ∀ v, β → ∀ i, P v i → G v i} {y : ∀ v i, Q v i → G v i}
    (ho : Ordered I t) (p : ∀ v, FreePath (Γ v) (Δ v) (l v) (b v))
    (a : ∀ v, Stable (Δ v) I (m v) (pull (x v) (l v)) t (y v)) :
    ∃ (A : α → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Nonempty (A i))
      (Λ : Ctx T A) (j : ∀ i, A i → ∀ v, P v i) (e : ∀ i, A i ≃ (∀ v, Q v i)),
      FreePath (Ctx.pi Γ) Λ j (∑ v, b v) ∧ (Ctx.pi Δ).Iso Λ e ∧
      (∀ i w v, j i w v = l v i (e i w v)) ∧
      Stable Λ I (multiplyAt m)
        (pull (P := fun i => ∀ v, P v i) (fun k i r v => x v k i (r v)) j)
        t (fun i w v => y v i (e i w v)) := by
  obtain ⟨A,_,_,Λ,j,e,r,d,s⟩ := gather p
  refine ⟨A,_,_,Λ,j,e,r,d,s,stable_pi ho ?_⟩
  intro v
  have ext := (Erdos366.DigitMotion.pi_ext Δ v).trans d.ext
  have hv := stable_pull (a v) ext
  have eq : (fun k i w => x v k i (j i w v)) =
      (fun k i w => x v k i (l v i (e i w v))) :=
    funext fun k => funext fun i => funext fun w => congrArg (x v k i) (s i w v)
  change Stable Λ I (m v) (fun k i w => x v k i (j i w v)) t (fun i w => y v i (e i w v))
  rw [eq]
  exact hv

end
end Erdos366.JointGate
