import AY78Fee
import AY78Shared
import AY78Read


namespace Erdos366.SharedEval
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    {π : ∀ j i, G i →+ F j i} {q : List κ}
    {a b c : κ → ℝ} {h₀ h₁ hm : ℝ}
    {ha : ∀ j, a j ≤ h₀} {hb : ∀ j, b j ≤ h₁} {hc : ∀ j, c j ≤ hm}
    {p₀ p₁ pm : Asymptotic u}

theorem shared_bound {z : β → ∀ i, P i → G i}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ho : Ordered I r)
    (u₀ : Stocks Γ z r) (u₁ : Stocks Δ z r) (um : Stocks Ξ z r)
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price)
    (ev : Shared t Γ Δ Ξ I m z r) (h : ∀ j ∈ q, c j = (1-t)*a j + t*b j)
    (r₀ : Reads Γ I m z r π q a ha p₀)
    (r₁ : Reads Δ I m z r π q b hb p₁)
    (rm : Reads Ξ I m z r π q c hc pm) :
    pm ≤ (1-t) • p₀ + t • p₁ := by
  obtain ⟨E,_,_,L,H,W,l,k,v,A,f,g,i,s₀,s₁,sm⟩ := ev
  have eq := total_bound ht (fun j i => π j i ∘ v i) q h A (fun _ => id)
  rw [read_eq ho um rm i sm,read_eq ho u₀ r₀ f s₀,read_eq ho u₁ r₁ g s₁] at eq
  exact unbill (same_fee f g i hp) eq

theorem tree_bound {A : ∀ i, Env (Q i)} {f : ∀ i, P i → Q i}
    {w : β → ∀ i, Q i → G i}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ho : Ordered I r)
    (u₀ : Stocks Γ (pull w f) r) (u₁ : Stocks Δ (pull w f) r) (um : Stocks Ξ (pull w f) r)
    (a' : Aligned t Γ Δ Ξ) (x : Γ.Assigns A f) (y : Δ.Assigns A f) (z : Ξ.Assigns A f)
    {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop) (hw : Stocks (Ctx.base T A) w r)
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price)
    (h : ∀ j ∈ q, c j = (1-t)*a j + t*b j)
    (r₀ : Reads Γ I m (pull w f) r π q a ha p₀)
    (r₁ : Reads Δ I m (pull w f) r π q b hb p₁)
    (rm : Reads Ξ I m (pull w f) r π q c hc pm) :
    pm ≤ (1-t) • p₀ + t • p₁ :=
  shared_bound ht ho u₀ u₁ um hp (share_eval a' x y z hd ho hw m) h r₀ r₁ rm

end
end Erdos366.SharedEval
