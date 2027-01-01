import BN78Tail

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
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
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.BinaryGate Erdos366.DigitMotion 
open Erdos366.FreshGate (ambient)
variable {V β : Type} {F : V → Type} [∀ v, Field (F v)]
    {P : ∀ v, PlaceData (F v)} {n : V → ℕ} {d : β → V → ℕ}
variable [Fintype V] [Fintype β] [∀ v, Fintype (F v)]
    {tag : β → Sector} {s : Tree β Unit} {S : Shape} {J : Sector} {δ B h : ℝ}
open Erdos366.GuardShift

open Erdos366.TapPrice Erdos366.Projection
omit [Fintype V] [∀ v, Fintype (F v)] in
theorem recover_place (v : V) (hn : 0 < n v)
    (x y : Batch P n) (e : ∀ a : Slot n, truncate P a x = truncate P a y) :
    x v = y v := by
  let j := n v - 1
  have lt : j < n v := by unfold j; omega
  have eq : j+1 = n v := by unfold j; omega
  have f := e ⟨v,j,lt⟩
  let h : powerIdeal (P v) (n v) ≤ powerIdeal (P v) (j+1) := by rw [eq]
  change Ideal.Quotient.factor h (x v) = Ideal.Quotient.factor h (y v) at f
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (x v)
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (y v)
  rw [← hp,← hq,Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk] at f
  rw [← hp,← hq]
  change reduceAt (P v) (j+1) p = reduceAt (P v) (j+1) q at f
  rw [eq] at f
  exact f

theorem full_price (hn : ∀ v, 0 < n v) (q : List (Slot n)) (cover : ∀ i, i ∈ q)
    {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx T Q) (y : ∀ i, Q i → Batch P n) (h : ℝ) :
    sequential (asks T (fun a i => project P a i ∘ y i) q (fun _ => h)) Γ (fun _ => id) =
      Erdos366.ReplaceGate.charge Γ y h := by
  let c := ticket T (G := fun _ => Batch P n) y h
  have e : Erdos366.VectorGate.Complete
      (asks T (fun a i => project P a i ∘ y i) q (fun _ => h)) c := by
    intro D _ _ Δ f
    simp only [asks,List.forall_mem_map,c,ticket,Function.comp_def,Ctx.supplies_tap]
    refine Iff.trans ?_ (Ctx.supplies_tap (X := fun _ => Batch P n)).symm
    constructor
    · intro z
      refine (Ctx.at_pi (Γ := Δ) (X := fun v _ => Cut (P v) (n v))
        (x := fun i w => y i (f i w))).mpr fun v => ?_
      have all := (Ctx.at_pi (X := fun a : Slot n => fun _ => Cut (P a.1) (a.2.val+1))
        (x := fun i w a => project P a i (y i (f i w)))).mpr (fun a => z a (cover a))
      exact all.of_factors (.of_forall fun _ _ _ g => recover_place v (hn v) _ _ (fun a => congrFun g a))
    · intro z a _
      exact z.map (Y := fun _ => Cut (P a.1) (a.2.val+1)) (fun i => project P a i)
  exact complete_price e Γ (fun _ => id)

end
end Erdos366.AgreeGate
