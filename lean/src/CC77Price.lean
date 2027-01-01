import BG79Supply
namespace Erdos366.RegisterGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReplaceGate

variable {α ι : Type} {u : Ultrafilter α} {T : Series u}
    {P X : α → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {I : ι → Sector}

def ticket (H : ∀ r, Probe T (I r) X) (x : ι → ∀ i, P i → X i) (r : ι) :
    Request T P := ⟨X,raw (H r),x r⟩

def seedsOf (H : ∀ r, Probe T (I r) X) (l : List ι) :=
  (l.map (fun r => (raw (H r)).seed.price)).sum

/-- An actual successive attachment, in the specified order. Repeated
indices are retained. Every attached reading is still supplied at the end. -/
theorem attach_priced (H : ∀ r, Probe T (I r) X) (x : ι → ∀ i, P i → X i)
    (q : ι → ℝ) (hc : ∀ r, (H r).defect (Probe.tap 0) = Asymptotic.const u (q r))
    (l : List ι) {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx T Q) (j : ∀ i, Q i → P i)
    (floor : ∀ r, Held Γ (I r) 0 (fun i z => x r i (j i z))) :
    ∃ (R : α → Type) (_ : ∀ i, Fintype (R i)) (_ : ∀ i, Nonempty (R i))
      (Ξ : Ctx T R) (f : ∀ i, R i → Q i),
      Γ.Ext Ξ f ∧ (∀ r ∈ l, Ξ.Supplies (raw (H r)) (fun i z => x r i (j i (f i z)))) ∧
      Ξ.price - Γ.price - seedsOf H l = sequential (l.map (ticket H x)) Γ j ∧
      0 ≤ sequential (l.map (ticket H x)) Γ j ∧
      sequential (l.map (ticket H x)) Γ j ≤ Asymptotic.const u (l.map q).sum := by
  induction l generalizing Q with
  | nil =>
    refine ⟨Q,inferInstance,inferInstance,Γ,fun _ => id,Ctx.ext_refl _,?_,?_,?_,?_⟩ <;>
      simp [seedsOf,sequential]
  | cons r l ih =>
    let y := fun i z => x r i (j i z)
    let A := raw (H r)
    let B := fun i => Q i × A.Y i
    let fb : ∀ i, Fintype (B i) := fun i => Fintype.ofFinite (B i)
    let Γ' := Γ.att A y
    let j' := fun i (z : B i) => j i z.1
    have e := Γ.att_ext A y
    obtain ⟨R,fr,nr,Ξ,f,h,hs,he,hn,hu⟩ := ih (Q := B) Γ' j' (fun k => (floor k).pull e)
    have cost : Γ.inc A y ≤ Asymptotic.const u (q r) :=
      ((floor r).cost (H r)).trans_eq (hc r)
    have step : sequential ((r::l).map (ticket H x)) Γ j =
        Γ.inc A y + sequential (l.map (ticket H x)) Γ' j' := rfl
    refine ⟨R,fr,nr,Ξ,fun i z => (f i z).1,e.trans h,?_,?_,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hh
      · exact (Γ.supplies_att A y).ext h
      · exact hs k hh
    · rw [step,← he]
      change Ξ.price - Γ.price - (A.seed.price + seedsOf H l) =
        Γ'.price - Γ.price - A.seed.price + (Ξ.price - Γ'.price - seedsOf H l)
      abel
    · rw [step]
      exact add_nonneg (Γ.inc_nonneg A y) hn
    · rw [step,List.map_cons,List.sum_cons,map_add]
      exact add_le_add cost hu

end
end Erdos366.RegisterGate
