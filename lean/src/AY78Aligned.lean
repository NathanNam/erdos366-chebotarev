import AX78Evaluate
import AX78Model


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

def Aligned (t : ℝ) (Γ Δ Ξ : Ctx T P) :=
  Γ.A = Ξ.A ∧ Δ.A = Ξ.A ∧ ∀ᶠ i in u, Body.Slide t (Γ.b i) (Δ.b i) (Ξ.b i)

theorem Aligned.price (a : Aligned t Γ Δ Ξ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Ξ.price ≤ (1-t) • Γ.price + t • Δ.price :=
  Ctx.price_slide ht a.1 a.2.1 a.2.2

theorem Aligned.attach (a : Aligned t Γ Δ Ξ) (S : Raw T G) (x : ∀ i, P i → G i) :
    Aligned t (Γ.att S x) (Δ.att S x) (Ξ.att S x) := by
  refine ⟨?_,?_,?_⟩
  · funext i
    simp only [Ctx.att_A,a.1]
  · funext i
    simp only [Ctx.att_A,a.2.1]
  filter_upwards [a.2.2] with i hi
  simp only [Ctx.att_b]
  exact (hi.comap Prod.fst).add (.refl _)

theorem Aligned.taps (a : Aligned t Γ Δ Ξ) (x : ∀ i, P i → G i)
    {l r m : ℝ} (hm : m = (1-t)*l + t*r) :
    Aligned t (Γ.att (Raw.tap (fun _ => up l)) x) (Δ.att (Raw.tap (fun _ => up r)) x)
      (Ξ.att (Raw.tap (fun _ => up m)) x) := by
  refine ⟨?_,?_,?_⟩
  · funext i
    simp only [Ctx.att_A,a.1,Raw.tap,Raw.ofBody]
  · funext i
    simp only [Ctx.att_A,a.2.1,Raw.tap,Raw.ofBody]
  filter_upwards [a.2.2] with i hi
  simp only [Ctx.att_b,Raw.tap,Raw.ofBody,hm,up_add,up_mul,Body.comap_tap]
  exact (hi.comap Prod.fst).add (Body.slide_tap ..)

end
end Erdos366.SharedEval
