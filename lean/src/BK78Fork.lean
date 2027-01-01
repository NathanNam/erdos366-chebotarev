import BK78Merge
import BK78Route
import BK78Signal

namespace Erdos366.RecursiveGate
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate
open Erdos366.RawPacket Erdos366.DigitMotion

variable {F : Type} [Field F] [Fintype F] {n N : ℕ} {I J B C : Sector}
    {β γ ρ : Type} [Fintype β] [Fintype γ] [Fintype ρ]

open Erdos366.GateExpansion

/-- The two subtrees need neither the same shape nor the same number of
letters. They must supply vectors of the same length at this join. -/
theorem fork_tracks {tag : ρ → Sector} {m : ρ → ℕ} {a : Table α F m N}
    {s : Tree β Unit} {t : Tree γ Unit} {x : Input T F B n} {y : Input T F C n}
    {z : Input T F J (2*n)} (e : (β ⊕ γ) ≃ ρ) (j : J ≤ I) (hn : 2*n ≤ N)
    (p : Tracks (tag ∘ left e) (m := m ∘ left e) (fun b => a (left e b)) I s x)
    (q : Tracks (tag ∘ right e) (m := m ∘ right e) (fun b => a (right e b)) I t y)
    (join : Joined I x y z) :
    Tracks tag a I (.node J () (rename (left e) s) (rename (right e) t)) z := by
  obtain ⟨Q,_,_,Δ,k,b,v,d,path,h,u₀,ev⟩ := p
  obtain ⟨E,_,_,Ω,o,c,w,f,path',h',u₁,ew⟩ := q
  obtain ⟨l,g,up,fr⟩ := join
  obtain ⟨A,_,_,Λ,r,σ,i₁,i₂,pr,iso,c₁,c₂,base,top⟩ :=
    route path path' u₀ u₁ (divide T F tag m e) up
  have a₁ := stable_pull h c₁
  have a₂ := stable_pull h' c₂
  have out := Erdos366.DoubleGate.via_map j (follows_pull fr iso.ext)
    (fun _ => packIn F (2*n) N)
  refine ⟨A,_,_,Λ,r,_,_,σ,pr,merge (rewire a₁ (left e) ?_)
    (rewire a₂ (right e) ?_) (replace_source out ?_),iso,.of_forall fun _ _ => rfl⟩
  · intro b i u
    exact congrArg (a (left e b) i) (congrArg (fun v => v.1 b) (base i u)).symm
  · intro b i u
    exact congrArg (a (right e b) i) (congrArg (fun v => v.2 b) (base i u)).symm
  · filter_upwards [ev,ew] with i l₀ r₀
    intro u
    change packIn F (2*n) N (multiply x y i (l i (σ i u))) =
      op F N (v i (i₁ i u)) (w i (i₂ i u))
    rw [l₀,r₀,op_eq _ _ hn,top]
    rfl

end
end Erdos366.RecursiveGate
