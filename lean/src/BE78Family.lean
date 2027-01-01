import BE78Result

namespace Erdos366.ForestGate
open Erdos366.TapPrice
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α β δ κ : Type} {u : Ultrafilter α} {T : Series u}
    {I : Sector} {r : κ → Tree β δ} [Fintype β] {V : Type} [Fintype V] {A : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    {v : κ → V} {d : β → V → ℕ}
    {k : κ → ℕ} {K D ε ρ : κ → ℝ} {h Z s : ℝ} {c : κ → β → ℝ} {tag : β → Sector}
    {R : κ → α → Type} [∀ a i, CommRing (R a i)] [∀ a i, Finite (R a i)]
    {F : κ → α → Type} [∀ a i, Field (F a i)] [∀ a i, Finite (F a i)]
    {t : ∀ a i, R a i} {q : ∀ a i, R a i →+* F a i}
    {f : ∀ a b, ℕ → ∀ i, Words A (d b) → R a i}


theorem install_family (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ho : ∀ a, Situated I (r a)) (lab : ∀ a, labels tag (r a)) (s : ℝ) (l : List κ)
    (k : κ → ℕ) (f : ∀ a b, ℕ → ∀ i, Words A (d b) → R a i) (v : κ → V) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (e : ∀ i, Q i → ∀ b, Words A (d b)) (b : Asymptotic u),
      FreePath (warm T tag A d |s| s) Δ e b ∧ ∀ a : κ,
      ∃ (y : Sheet Q (R a) (layout (k a) (fun b => d b (v a)) (r a))),
        a ∈ l → Built Δ I (k a) (fun b => d b (v a)) (feedDigits (f a) e) (r a) y := by
  induction l with
  | nil =>
    refine ⟨_,_,_,_,_,_,.start,?_⟩
    exact fun _ => ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨Q,_,_,Δ,e,_,p,old⟩ := ih
    obtain ⟨Q',_,_,Λ,j,_,y,path,_,aout⟩ :=
      build hc (ho a) (lab a) (extends_free p) (k a) (fun b => d b (v a)) (f a)
    refine ⟨Q',_,_,Λ,_,_,compose p path,?_⟩
    intro m
    by_cases he : m = a
    · subst m
      exact ⟨y,fun _ => aout⟩
    obtain ⟨y',hy⟩ := old m
    refine ⟨fun i => y' i ∘ j i,fun hm => ?_⟩
    exact built_pull (hy ((List.mem_cons.mp hm).resolve_left he)) (extends_free path)

end
end Erdos366.ForestGate
