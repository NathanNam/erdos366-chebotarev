import BD78Install

namespace Erdos366.DoubleGate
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
variable {α κ : Type} {u : Ultrafilter α} {T : Series u}
    {I B J : Sector} {V : Type} [Fintype V] {A : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    {v : κ → V} {d : Fin 3 → V → ℕ}
    {k : κ → ℕ} {K D ε ρ : κ → ℝ} {h Z s : ℝ} {c : κ → Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : κ → α → Type} [∀ a i, CommRing (R a i)] [∀ a i, Finite (R a i)]
    {F : κ → α → Type} [∀ a i, Field (F a i)] [∀ a i, Finite (F a i)]
    {t : ∀ a i, R a i} {q : ∀ a i, R a i →+* F a i}
    {f : ∀ a b, ℕ → ∀ i, Words A (d b) → R a i}

theorem install_family (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ho : Situated I (branch tag B J)) (s : ℝ) (l : List κ)
    (k : κ → ℕ) (f : ∀ a b, ℕ → ∀ i, Words A (d b) → R a i)
    (v : κ → V) (t : ∀ a i, R a i) (q : ∀ a i, R a i →+* F a i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (e : ∀ i, Q i → ∀ b, Words A (d b)) (b : Asymptotic u),
      FreePath (warm T tag A d |s| s) Δ e b ∧ ∀ a : κ,
      ∃ (y : ∀ i, Q i → Board (k a) (R a i)) (z : ∀ i, Q i → R a i) (w : ∀ i, Q i → F a i),
        a ∈ l → Installed Δ I B J e (k a) (f a) (v a) (t a) (q a) y z w := by
  induction l with
  | nil =>
    refine ⟨_,_,_,_,_,_,.start,?_⟩
    exact fun _ => ⟨0,0,0,by simp⟩
  | cons a l ih =>
    obtain ⟨Q,_,_,Δ,e,_,p,r⟩ := ih
    obtain ⟨Q',_,_,Λ,j,_,y,z,w,path,aout⟩ :=
      install hc ho (extends_free p) (k a) (f a) (v a) (t a) (q a)
    refine ⟨Q',_,_,Λ,_,_,compose p path,?_⟩
    intro m
    by_cases he : m = a
    · subst m
      exact ⟨y,z,w,fun _ => aout⟩
    obtain ⟨y',z',w',old⟩ := r m
    refine ⟨fun i => y' i ∘ j i,fun i => z' i ∘ j i,fun i => w' i ∘ j i,fun hm => ?_⟩
    exact installed_pull (old ((List.mem_cons.mp hm).resolve_left he)) (extends_free path)

end
end Erdos366.DoubleGate
