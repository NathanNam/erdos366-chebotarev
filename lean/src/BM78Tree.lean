import BM78Join

namespace Erdos366.SupplyGate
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
open Erdos366.GateExpansion Erdos366.BinaryGate Erdos366.JointGate
open Erdos366.GateHeat hiding ambient
open Erdos366.FreshGate (ambient)
variable {W : World T} {B C J : Sector} {h z : ℝ} {n : ℕ}
    {F : Type} [Field F] [Finite F]

variable {V : Type} {k : V → Type} [∀ v, Field (k v)] [∀ v, Fintype (k v)]
    {N : V → ℕ}
open Erdos366.RecursiveGate
variable {β γ ρ : Type}

theorem unrename {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : ρ → ∀ i, G i →+ G i →+ G i} {v : W.Val G}
    {P : Sector → W.Val G → W.Val G → Prop} {s : Tree β ρ} (f : β → γ)
    (x : γ → W.Val G) (a : Run W m x P (rename f s) v) :
    Run W m (x ∘ f) P s v := by
  induction s generalizing v with
  | leaf => exact a
  | node _ _ _ _ l r =>
    obtain ⟨u,w,p,q,t⟩ := a
    exact ⟨u,w,l p,r q,t⟩

def Ready (W : World T) (B : Sector) (n : ℕ) (h z : ℝ) (v : V)
    (x : W.Val (fun _ => RawRows k N)) :=
  ∀ i < N v, W.Typed B (coord W v i x) ∧
    (i < n → W.At (up (tempAt h z n i)) (coord W v i x)) ∧
    (n ≤ i → ∀ a, W.At (up a) (coord W v i x))

theorem hot_tree [Fintype V] {l : Layout ambient J n} {tag : β → Sector}
    {m : β → ℕ} {s : Tree β Unit} {v : V} {x : β → W.Val (fun _ => RawRows k N)}
    {y : W.Val (fun _ => RawRows k N)} (idx : Indexed l tag m s)
    (p : ∀ b, Ready W (tag b) (m b) h z v (x b))
    (run : Realizes W ambient (cross k N) x s y) :
    many W l h z v y := by
  induction idx generalizing y with
  | tip B n j =>
    change y = x () at run
    subst y
    intro i hi
    obtain ⟨tx,a,b⟩ := p () i hi
    refine ⟨tx,?_⟩
    rcases lt_or_ge i n with f|f
    · exact .inr ⟨_,⟨f,rfl⟩,a f⟩
    · exact .inl (b f)
  | @fork B C J n j g l r β γ ρ _ _ tag m s t e a b L R =>
    obtain ⟨u,w,c,d,f⟩ := run
    exact hot_join j g (L (x := x ∘ left e) (fun i => p (left e i)) (unrename (left e) x c))
      (R (x := x ∘ right e) (fun i => p (right e i)) (unrename (right e) x d)) f

omit [∀ v, Fintype (k v)] in
theorem hot_output {l : Layout ambient J n} {d : ℝ} {v : V}
    {y : W.Val (fun _ => RawRows k N)} (hd : 0 < d)
    (ht : d ≤ threshold (Erdos366.SiteGate.depth (plan l)))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth d) (by unfold halfWidth; positivity))
    (a : Directed d l)
    (b : many W l (h + Erdos366.SiteGate.depth (plan l) * (d*|z|)) z v y)
    {i : ℕ} (hi : i < N v) :
    W.At (up (tempAt h z n i)) (coord W v i y) := by
  rcases (b i hi).2 with f|⟨w,c,f⟩
  · exact f _
  · exact f.cool (fun _ => by simpa only [temp_up] using raised l hd ht r a c)

end
end Erdos366.SupplyGate
